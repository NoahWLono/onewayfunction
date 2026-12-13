import OWF.ILDistance

namespace OWF.IL

/-- Complement the test on the full pair of public output and proposed input. -/
def complement (P : Event) : Event := fun y x => !(P y x)

private theorem split_count (xs : List Bits) (p : Bits → Bool) :
    count xs p + count xs (fun x => !(p x)) = xs.length := by
  unfold count
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem real_complement (f : Bits → Bits) (n : Nat) (P : Event) :
    real f n P + real f n (complement P) = 2^n := by
  unfold real W complement
  rw [sum_map_indicator, sum_map_indicator]
  exact (split_count (words n) (fun x => P (f x) x)).trans (words_length n)

theorem sampled_complement (f : Bits → Bits) (A : Attack) (k n : Nat) (P : Event) :
    sampled f A k n P + sampled f A k n (complement P) = trials k n := by
  unfold sampled W hits complement
  rw [← sum_map_add]
  simp only [split_count, words_length, List.map_const', List.sum_replicate_nat]
  exact Nat.mul_comm _ _

theorem close_symm {f : Bits → Bits} {A : Attack} {k n d : Nat}
    (hc : Close f A k n d) (P : Event) :
    n^d * (real f n P * 2^(coins k n)) < n^d * sampled f A k n P + trials k n := by
  have hs := congrArg (fun t => n^d * t) (sampled_complement f A k n P)
  have hr := congrArg (fun t => n^d * (t * 2^(coins k n))) (real_complement f n P)
  simp only [Nat.add_mul, Nat.mul_add] at hs hr
  rw [Nat.mul_comm (2^n)] at hr
  have hp := hc (complement P)
  unfold trials at *
  omega

/-- Absolute difference of the two event probabilities, with the common
    denominator trials k n cleared. At most one subtraction is nonzero. -/
def eventGap (f : Bits → Bits) (A : Attack) (k n : Nat) (P : Event) :=
  let a := sampled f A k n P
  let b := real f n P * 2^(coins k n)
  (a-b) + (b-a)

/-- Quantifying the absolute gap over all tests is equivalent to the
    one-sided criterion. The event can be chosen separately for each n. -/
theorem close_iff_gap {f : Bits → Bits} {A : Attack} {k n d : Nat} :
    Close f A k n d ↔ ∀ P : Event, n^d * eventGap f A k n P < trials k n := by
  constructor
  · intro h P
    have h₁ := h P
    have h₂ := close_symm h P
    unfold eventGap
    simp only [Nat.mul_add, Nat.mul_sub]
    omega
  · intro h P
    have h₁ := h P
    unfold eventGap at h₁
    simp only [Nat.mul_add, Nat.mul_sub] at h₁
    omega

/-- Check the inversion winning condition. Any preimage of length n counts. -/
def verifies (f : Bits → Bits) (n : Nat) : Event :=
  fun y z => decide (z.length = n ∧ f z = y)

theorem real_verifies (f : Bits → Bits) (n : Nat) : real f n (verifies f n) = 2^n := by
  unfold real W
  rw [sum_map_indicator, List.filter_eq_self.mpr, words_length]
  intro x hx
  simp [verifies, mem_words.mp hx]

theorem sampled_verifies (f : Bits → Bits) (A : Attack) (k n : Nat) :
    sampled f A k n (verifies f n) = successes f A k n := by
  let score := fun x r => if wins f A n r (f x) then 1 else 0
  have h := sum_map_comm (words n) (words (coins k n)) score
  simp only [score, sum_map_indicator] at h
  exact h

/-- The true distribution passes the preimage test with probability one,
    while the attack passes with precisely its inversion probability. -/
theorem secure_far {f : Bits → Bits} (hs : Secure f) : Far f 1 := by
  intro A hA k
  obtain ⟨N,hN⟩ := hs A hA k 1
  refine ⟨max N 2, fun n hn hc => ?_⟩
  have hl := hN n (by omega)
  have hh := close_symm hc (verifies f n)
  rw [real_verifies, sampled_verifies, Nat.mul_comm (2^n)] at hh
  have ht := Nat.mul_le_mul_right (trials k n) (show 2 ≤ n by omega)
  rw [Nat.pow_one] at hl hh
  unfold trials at *
  omega

end OWF.IL
