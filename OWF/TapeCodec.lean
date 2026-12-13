import OWF.Tape
import OWF.Codec
import OWF.UArith

namespace OWF.TM

private def cell : Cell → Bits
  | none => [false,false]
  | some b => [true,b]

private def side : List Cell → Bits
  | [] => []
  | c :: cs => cell c ++ side cs

/-- Two bits per cell, with the left and right halves packed separately. -/
def encTape (t : Tape) : Bits := joinB (side t.left) (side t.right)

private theorem cell_length (c : Cell) : (cell c).length = 2 := by cases c <;> rfl

private theorem side_length (cs : List Cell) : (side cs).length = 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [side, List.length_append, cell_length, ih, List.length_cons]; omega

theorem encTape_bound (t : Tape) : (encTape t).length ≤ 8*(t.left.length+t.right.length+1) := by
  rw [encTape, joinB_length, side_length, side_length]
  omega

private def headCell (s : Bits) : Bits :=
  if decide (s = []) then cell none else s.take 2

private def pushCell (p : Bits × Bits) : Bits :=
  if decide (p.1 = cell none) && decide (p.2 = []) then [] else p.1 ++ p.2

private theorem poly_headCell : Poly headCell :=
  Poly.branch (Poly.eqB.comp (Poly.ident.pair (Poly.const []))) (Poly.const _)
    (Poly.take.comp ((Poly.const [false,false]).pair Poly.ident))

private theorem poly_pushCell : Poly pushCell :=
  Poly.branch ((Poly.eqB.comp (Poly.fst.pair (Poly.const _))).conj
    (Poly.eqB.comp (Poly.snd.pair (Poly.const [])))) (Poly.const []) Poly.append

private theorem poly_skipCell : Poly (fun s : Bits => s.drop 2) :=
  Poly.drop.comp ((Poly.const [false,false]).pair Poly.ident)

private theorem cell_eq (a b : Cell) : cell a = cell b ↔ a = b := by
  cases a <;> cases b <;> simp [cell]

@[simp] private theorem headCell_side (cs : List Cell) : headCell (side cs) = cell (hd cs) := by
  cases cs with
  | nil => rfl
  | cons c cs => cases c <;> rfl

@[simp] private theorem skipCell_side (cs : List Cell) : (side cs).drop 2 = side cs.tail := by
  cases cs with
  | nil => rfl
  | cons c cs => cases c <;> rfl

@[simp] private theorem pushCell_side (c : Cell) (cs : List Cell) :
    pushCell (cell c,side cs) = side (consCell c cs) := by
  have he : side cs = [] ↔ cs = [] := by
    constructor
    · intro h
      have hl := side_length cs
      rw [h, List.length_nil] at hl
      exact List.length_eq_zero_iff.mp (by omega)
    · rintro rfl; rfl
  simp only [pushCell, Bool.and_eq_true, decide_eq_true_eq, cell_eq, he, consCell]
  split <;> rfl

theorem poly_left : ∃ f : Bits → Bits, Poly f ∧ ∀ t : Tape, f (encTape t) = encTape t.goLeft := by
  refine ⟨_,(poly_skipCell.comp poly_fstB).joinB (poly_pushCell.comp
    ((poly_headCell.comp poly_fstB).pair poly_sndB)),fun t => ?_⟩
  simp [encTape, Tape.goLeft]

theorem poly_right : ∃ f : Bits → Bits, Poly f ∧ ∀ t : Tape, f (encTape t) = encTape t.goRight := by
  refine ⟨_,(poly_pushCell.comp ((poly_headCell.comp poly_sndB).pair poly_fstB)).joinB
    (poly_skipCell.comp poly_sndB),fun t => ?_⟩
  simp [encTape, Tape.goRight, Tape.read]

theorem poly_write (c : Cell) :
    ∃ f : Bits → Bits, Poly f ∧ ∀ t : Tape, f (encTape t) = encTape (t.write c) := by
  refine ⟨_,poly_fstB.joinB (poly_pushCell.comp
    ((Poly.const (cell c)).pair (poly_skipCell.comp poly_sndB))),fun t => ?_⟩
  simp [encTape, Tape.write]

theorem poly_read (c : Cell) :
    ∃ f : Bits → Bool, Poly f ∧ ∀ t : Tape, f (encTape t) = decide (t.read = c) := by
  refine ⟨_,Poly.eqB.comp ((poly_headCell.comp poly_sndB).pair (Poly.const (cell c))),fun t => ?_⟩
  simp [encTape, Tape.read, cell_eq]

private def writeStep (p : Bits × Bits × Bits) : Bits :=
  p.2.2 ++ [true] ++ (p.1.drop p.2.1.length).take 1

private theorem poly_writeStep : Poly writeStep :=
  Poly.append.comp ((Poly.append.comp ((Poly.snd.comp Poly.snd).pair (Poly.const [true]))).pair
    (Poly.take.comp ((Poly.const [true]).pair
      (Poly.drop.comp ((Poly.fst.comp Poly.snd).pair Poly.fst)))))

private theorem write_shift (x : Bits) (b : Bool) (i : Nat) :
    indexed writeStep (b :: x) [] (i+1) = true :: b :: indexed writeStep x [] i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [indexed, ih, indexed]
    simp only [writeStep, unary_length, List.drop_succ_cons, List.cons_append]

private theorem write_exact (x : Bits) :
    indexed writeStep x [] x.length = side (x.map some) := by
  induction x with
  | nil => rfl
  | cons b x ih => rw [List.length_cons, write_shift, ih]; rfl

private theorem write_bound (x : Bits) (i : Nat) :
    (indexed writeStep x [] i).length ≤ 2*i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [indexed, writeStep]
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
    omega

theorem poly_word : Poly (fun x : Bits => encTape (word x)) := by
  have ht : UPoly (fun x : Bits => x.length) := UPoly.len Poly.ident
  have h := poly_indexed ht (Poly.const []) ((UPoly.const 2).mul ht) poly_writeStep
    (fun x i hi => Nat.le_trans (write_bound x i) (Nat.mul_le_mul_left _ hi))
  simp only [write_exact] at h
  exact (Poly.const []).joinB h

/-- The length of the accumulator is exactly the next cell index.
    A blank freezes the accumulator and the index. -/
private def readStep (p : Bits × Bits) : Bits :=
  let z := p.1.drop (2*p.2.length)
  if decide (z.take 1 = [true]) then p.2 ++ (z.drop 1).take 1 else p.2

private theorem poly_readStep : Poly readStep := by
  have hz : Poly (fun p : Bits × Bits => p.1.drop (2*p.2.length)) := by
    simpa only [unary_length] using Poly.drop.comp
      (Poly.pair ((UPoly.const 2).mul (UPoly.len (X := Bits × Bits) Poly.snd)) Poly.fst)
  exact Poly.branch (Poly.eqB.comp
      ((Poly.take.comp ((Poly.const [true]).pair hz)).pair (Poly.const [true])))
    (Poly.append.comp (Poly.snd.pair (Poly.take.comp ((Poly.const [true]).pair
      (Poly.drop.comp ((Poly.const [true]).pair hz)))))) Poly.snd

private theorem read_shift (cs : List Cell) (b : Bool) (i : Nat) :
    iterateBits readStep (side (some b :: cs)) [] (i+1) =
      b :: iterateBits readStep (side cs) [] i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterateBits, ih, iterateBits]
    simp only [readStep, side, cell, List.cons_append, List.nil_append, List.length_cons,
      Nat.mul_succ, List.drop_succ_cons]
    split <;> rfl

private theorem read_stop (s : Bits) (h : readStep (s,[]) = []) (i : Nat) :
    iterateBits readStep s [] i = [] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterateBits, ih, h]

private theorem read_exact (cs : List Cell) (i : Nat) (hi : cs.length ≤ i) :
    iterateBits readStep (side cs) [] i = decode cs := by
  induction cs generalizing i with
  | nil => exact read_stop _ rfl _
  | cons c cs ih =>
    cases c with
    | none => exact read_stop _ rfl _
    | some b =>
      rw [List.length_cons] at hi
      cases i with
      | zero => omega
      | succ i => rw [read_shift, ih i (by omega), decode]

private theorem read_bound (s : Bits) (i : Nat) :
    (iterateBits readStep s [] i).length ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [iterateBits, readStep]
    dsimp only
    split <;> try simp only [List.length_append, List.length_take]
    all_goals omega

theorem poly_decode :
    ∃ f : Bits → Bits, Poly f ∧ ∀ t : Tape, f (encTape t) = decode t.right := by
  have h := Poly.loop Poly.ident (Poly.const []) Poly.ident poly_readStep
    (fun s i hi => Nat.le_trans (read_bound s i) hi)
  refine ⟨_,h.comp poly_sndB,fun t => ?_⟩
  simp only [encTape, sndB_joinB, side_length]
  exact read_exact t.right _ (by omega)

end OWF.TM
