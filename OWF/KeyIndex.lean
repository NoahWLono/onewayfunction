import OWF.KeyDefs

namespace OWF.Keys

/-- The program identifier is fixed and the input length uses a variable
    length binary code. -/
def key (i m : Nat) := joinB (unary i) (codeAt m)

theorem poly_key (i : Nat) : Poly (fun x : Bits => key i x.length) :=
  (Poly.const (unary i)).joinB codeAt_poly

private def rank : Bits → Nat
  | [] => 0
  | false :: x => rank x + rank x + 1
  | true :: x => rank x + rank x + 2

private theorem rank_code (m : Nat) : rank (codeAt m) = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hz : m = 0
    · subst m; rfl
    let j := (m-1)/2
    have hj : j < m := by unfold j; omega
    have he : m = j+j+1 ∨ m = j+j+2 := by unfold j; omega
    rcases he with he | he
    · rw [he, (codeAt_pair j).1, rank, ih j hj]
    · rw [he, (codeAt_pair j).2, rank, ih j hj]

private theorem rank_size (x : Bits) : 2^x.length ≤ rank x + 1 := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons a x ih =>
    rw [List.length_cons, Nat.pow_succ]
    cases a <;> rw [rank] <;> omega

theorem key_short (i : Nat) : ∃ M, ∀ m n, M ≤ m → m ≤ n → 2^(key i m).length ≤ n^2 := by
  refine ⟨2^(2*i+1)*2,fun m n hm hn => ?_⟩
  have hx := rank_size (codeAt m)
  rw [rank_code] at hx
  have hp : 0 < 2^(2*i+1) := Nat.pow_pos (by decide)
  rw [key, joinB_length, unary_length, Nat.pow_add, Nat.pow_two]
  calc
    _ ≤ 2^(2*i+1) * (2*n) := Nat.mul_le_mul_left _ (by omega)
    _ = 2^(2*i+1) * 2 * n := (Nat.mul_assoc _ _ _).symm
    _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)

/-- Search all possible input lengths up to the public budget.
    The fallback value zero also handles the empty code. -/
def index : Nat → Bits → Nat
  | 0, _ => 0
  | n+1, a => if codeAt (n+1) = a then n+1 else index n a

theorem index_code (m n : Nat) (h : m ≤ n) : index n (codeAt m) = m := by
  induction h with
  | refl => cases m <;> simp [index]
  | @step n h ih =>
    have hn : codeAt (n+1) ≠ codeAt m := by
      intro e
      have := congrArg rank e
      rw [rank_code, rank_code] at this
      change m ≤ n at h
      omega
    rw [index,if_neg hn,ih]

private theorem index_le (n : Nat) (a : Bits) : index n a ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [index]; split <;> omega

private def indexStep (p : (Bits × Bits) × Bits × Bits) : Bits :=
  let j := p.2.1.length + 1
  if decide (codeAt j = p.1.2) then unary j else p.2.2

private theorem poly_indexStep : Poly indexStep := by
  have hj : UPoly (fun p : (Bits × Bits) × Bits × Bits => p.2.1.length + 1) :=
    (UPoly.len (Poly.fst.comp Poly.snd)).add (UPoly.const 1)
  have hc : Poly (fun p : (Bits × Bits) × Bits × Bits => codeAt (p.2.1.length+1)) := by
    simpa only [unary_length] using codeAt_poly.comp hj
  exact Poly.branch (Poly.eqB.comp (hc.pair (Poly.snd.comp Poly.fst))) hj (Poly.snd.comp Poly.snd)

theorem poly_index : UPoly (fun p : Bits × Bits => index p.1.length p.2) := by
  have hi (p : Bits × Bits) (n : Nat) : indexed indexStep p [] n = unary (index n p.2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [indexed,indexStep,ih,unary_length,decide_eq_true_eq,index]
      split <;> rfl
  have hl : UPoly (fun p : Bits × Bits => p.1.length) := UPoly.len Poly.fst
  have h := poly_indexed hl (Poly.const []) hl poly_indexStep
    (fun p i hip => by rw [hi,unary_length]; exact Nat.le_trans (index_le _ _) hip)
  simpa only [UPoly,hi] using h

def family (p : Bits × Bits) :=
  VM.eval (unary p.2.length, fstB p.1, p.2.take (index p.2.length (sndB p.1)))

theorem poly_family : Poly family := by
  have hi := poly_index.comp (Poly.snd.pair (poly_sndB.comp Poly.fst))
  have ht := Poly.take.comp (Poly.pair hi Poly.snd)
  simp only [unary_length] at ht
  exact VM.poly_eval.comp ((Poly.size.comp Poly.snd).pair ((poly_fstB.comp Poly.fst).pair ht))

theorem family_key (i m n : Nat) (x : Bits) (hx : x.length = n) (h : m ≤ n) :
    row family (key i m) x = VM.eval (unary n, unary i, x.take m) := by
  simp only [row,family,key,hx,fstB_joinB,sndB_joinB,index_code m n h]

end OWF.Keys
