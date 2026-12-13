import OWF.Poly

namespace OWF

/-- Natural-number-valued computations with unary outputs. -/
def UPoly {X : Type} [Represent X] (f : X → Nat) : Prop :=
  Poly (fun x => unary (f x))

namespace UPoly

variable {X Y : Type} [Represent X] [Represent Y] {f g : X → Nat}

theorem const (n : Nat) : UPoly (fun _ : X => n) := Poly.const (unary n)

theorem len {b : X → Bits} (hb : Poly b) : UPoly (fun x => (b x).length) :=
  Poly.size.comp hb

theorem add (hf : UPoly f) (hg : UPoly g) : UPoly (fun x => f x + g x) := by
  simpa only [UPoly, unary, List.replicate_append_replicate] using
    Poly.append.comp (Poly.pair hf hg)

theorem mul (hf : UPoly f) (hg : UPoly g) : UPoly (fun x => f x * g x) := by
  simpa only [UPoly, unary_length] using Poly.smash.comp (Poly.pair hf hg)

theorem sub (hf : UPoly f) (hg : UPoly g) : UPoly (fun x => f x - g x) := by
  have h := Poly.drop.comp (Poly.pair hg hf)
  simp only [unary_length] at h
  simpa only [UPoly, unary, List.drop_replicate] using h

theorem pow (hf : UPoly f) (k : Nat) : UPoly (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [Nat.pow_zero] using (const 1 (X := X))
  | succ k ih => simpa only [Nat.pow_succ] using ih.mul hf

theorem eq (hf : UPoly f) (hg : UPoly g) : Poly (fun x => decide (f x = g x)) := by
  have h : ∀ n m, unary n = unary m ↔ n = m := by
    intro n m
    exact ⟨fun e => by simpa using congrArg List.length e, congrArg unary⟩
  simpa only [h] using Poly.eqB.comp (Poly.pair hf hg)

theorem le (hf : UPoly f) (hg : UPoly g) : Poly (fun x => decide (f x ≤ g x)) := by
  simpa only [Nat.sub_eq_zero_iff_le] using (hf.sub hg).eq (const 0)

theorem lt (hf : UPoly f) (hg : UPoly g) : Poly (fun x => decide (f x < g x)) :=
  (hf.add (const 1)).le hg

theorem comp {u : Y → Nat} {a : X → Y} (hu : UPoly u) (ha : Poly a) :
    UPoly (fun x => u (a x)) := Poly.comp (f := fun y => unary (u y)) hu ha

end UPoly

/-- An indexed loop makes the current iteration number available to its body. -/
def indexed {X : Type} (step : X × Bits × Bits → Bits) (x : X) (s : Bits) : Nat → Bits
  | 0 => s
  | i+1 => step (x, unary i, indexed step x s i)

/- The loop register consists of i ones, a delimiter, and the data.
The smaller loop reads the initial run of ones. -/
private def countStep (p : Bits × Bits) : Bits :=
  if decide ((p.1.drop p.2.length).take 1 = [true]) then p.2 ++ [true] else p.2

private def readCount (s : Bits) := iterateBits countStep s [] s.length

private theorem readCount_poly : Poly readCount := by
  have test : Poly (fun p : Bits × Bits => decide ((p.1.drop p.2.length).take 1 = [true])) :=
    Poly.eqB.comp ((Poly.take.comp ((Poly.const [true]).pair
      (Poly.drop.comp (Poly.snd.pair Poly.fst)))).pair (Poly.const [true]))
  have hs : Poly countStep :=
    Poly.branch test (Poly.append.comp (Poly.snd.pair (Poly.const [true]))) Poly.snd
  have bound (s : Bits) (i : Nat) : (iterateBits countStep s [] i).length ≤ i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [iterateBits, countStep]
      split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  exact Poly.loop (X := Bits) Poly.ident (Poly.const []) Poly.ident hs
    (fun s i h => Nat.le_trans (bound s i) h)

private def indexedReg (n : Nat) (s : Bits) : Bits := unary n ++ [false] ++ s

private theorem count_eq (n : Nat) (s : Bits) : readCount (indexedReg n s) = unary n := by
  have h (i : Nat) : iterateBits countStep (indexedReg n s) [] i = unary (min i n) := by
    induction i with
    | zero => simp [iterateBits, unary]
    | succ i ih =>
      rw [iterateBits, ih, countStep]
      by_cases hi : i < n
      · have hi' : i ≤ (unary n).length := by simp; omega
        have hd : ((indexedReg n s).drop i).take 1 = [true] := by
          rw [indexedReg, List.append_assoc, List.drop_append_of_le_length hi']
          rw [unary, List.drop_replicate, show n-i = (n-i-1)+1 by omega, List.replicate_succ]
          rfl
        simp only [Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left hi,
          unary_length, hd, decide_true, if_true]
        simp [unary, List.replicate_succ']
      · have hd : ((indexedReg n s).drop n).take 1 = [false] := by
          rw [indexedReg, List.append_assoc]
          simpa only [unary_length] using congrArg (List.take 1)
            (List.drop_left (l₁ := unary n) (l₂ := [false] ++ s))
        simp [Nat.min_eq_right (Nat.le_of_not_gt hi), Nat.min_eq_right (by omega : n ≤ i+1), hd]
  unfold readCount
  rw [h, Nat.min_eq_right]
  simp [indexedReg]

private def indexedBody {X : Type} (step : X × Bits × Bits → Bits) (p : X × Bits) : Bits :=
  let i := readCount p.2
  let reg := p.2.drop (i ++ [false]).length
  i ++ [true] ++ [false] ++ step (p.1, i, reg)

private theorem indexedBody_poly {X : Type} [Represent X]
    {step : X × Bits × Bits → Bits} (hs : Poly step) : Poly (indexedBody step) := by
  have hc : Poly (fun p : X × Bits => readCount p.2) := readCount_poly.comp Poly.snd
  have hd : Poly (fun p : X × Bits => p.2.drop (readCount p.2 ++ [false]).length) :=
    Poly.drop.comp ((Poly.append.comp (hc.pair (Poly.const [false]))).pair Poly.snd)
  exact Poly.append.comp ((Poly.append.comp
    ((Poly.append.comp (hc.pair (Poly.const [true]))).pair (Poly.const [false]))).pair
    (hs.comp (Poly.fst.pair (hc.pair hd))))

private theorem indexedBody_eq {X : Type} (step : X × Bits × Bits → Bits)
    (x : X) (s : Bits) (n : Nat) :
    iterateBits (indexedBody step) x (indexedReg 0 s) n =
      indexedReg n (indexed step x s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterateBits, ih, indexed]
    simp only [indexedBody, count_eq]
    simp only [indexedReg, List.drop_left]
    simp [unary, List.replicate_succ']

theorem poly_indexed {X : Type} [Represent X] {ticks cap : X → Nat}
    {init : X → Bits} {step : X × Bits × Bits → Bits}
    (ht : UPoly ticks) (hi : Poly init) (hc : UPoly cap) (hs : Poly step)
    (hb : ∀ x i, i ≤ ticks x → (indexed step x (init x) i).length ≤ cap x) :
    Poly (fun x => indexed step x (init x) (ticks x)) := by
  have initP : Poly (fun x => indexedReg 0 (init x)) :=
    Poly.append.comp ((Poly.const [false]).pair hi)
  have capP : Poly (fun x => unary (ticks x + 1 + cap x)) :=
    (ht.add (UPoly.const 1)).add hc
  have loopP : Poly (fun x => indexedReg (ticks x) (indexed step x (init x) (ticks x))) := by
    have bound (x : X) (i : Nat) (ht' : i ≤ (unary (ticks x)).length) :
        (iterateBits (indexedBody step) x (indexedReg 0 (init x)) i).length ≤
          (unary (ticks x + 1 + cap x)).length := by
      simp only [unary_length] at ht'
      rw [indexedBody_eq]
      simp only [indexedReg, List.length_append, unary_length, List.length_cons, List.length_nil]
      have := hb x i ht'
      omega
    simpa only [unary_length, indexedBody_eq] using
      Poly.loop ht initP capP (indexedBody_poly hs) bound
  have out := Poly.drop.comp ((Poly.append.comp (Poly.pair ht (Poly.const [false]))).pair loopP)
  simpa only [indexedReg, List.drop_left] using out

end OWF
