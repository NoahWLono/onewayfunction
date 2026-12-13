import OWF.IPProtocol

namespace OWF.IP

/-- A match contributes +1 and a mismatch contributes -1. This yields a
    signed correlation of twice the number of matches minus the sample size. -/
private theorem sign_match (a b : Bool) :
    χ a * χ b = 2 * ((if a = b then 1 else 0 : Nat) : Int) - 1 := by
  cases a <;> cases b <;> decide

private theorem aggregate (xs : List Bits) (s : Bits → Int) (p : Bits → Nat) (a : Int)
    (h : ∀ x, s x = 2 * (p x : Int) - a) :
    (xs.map s).sum = 2 * (((xs.map p).sum : Nat) : Int) - (xs.length : Int) * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h, ih,
      List.length_cons, Int.natCast_add, Int.natCast_add, Int.natCast_one, Int.add_mul,
      Int.one_mul]
    omega

theorem corr_agreement (n : Nat) (F : Bits → Bits → Bool) :
    corr n (fun x y => χ (F x y)) =
      2 * (W n (fun x => W n (fun y => if F x y = IL.dot x y then 1 else 0)) : Int) -
      ((2^n * 2^n : Nat) : Int) := by
  unfold W corr
  rw [Int.natCast_mul, ← words_length]
  apply aggregate
  intro x
  have h := aggregate (words n) (fun y => χ (F x y) * χ (IL.dot x y))
    (fun y => if F x y = IL.dot x y then 1 else 0) 1 (fun y => sign_match _ _)
  simpa only [Int.mul_one] using h

/-- The excess over random guessing is at most 2^(q-k-1) in
    normalized units. The inequality uses counts throughout. -/
theorem agreement_general {q : Nat} {F : Bits → Bits → Bool} (h : Talks q F) (k : Nat) :
    2 * W (2*k) (fun x => W (2*k) (fun y => if F x y = IL.dot x y then 1 else 0)) ≤
      2^(2*k) * 2^(2*k) + 2^(q+3*k) := by
  have hc := corr_bound h k
  rw [corr_agreement, ← Int.ofNat_two, ← Int.natCast_pow] at hc
  omega

/-- With q at most k-2 the protocol succeeds on at most five eighths
    of all input pairs. -/
theorem agreement_five_eighths {q : Nat} {F : Bits → Bits → Bool} (h : Talks q F)
    {k : Nat} (hk : q+2 ≤ k) :
    8 * W (2*k) (fun x => W (2*k) (fun y => if F x y = IL.dot x y then 1 else 0)) ≤
      5 * (2^(2*k) * 2^(2*k)) := by
  have hc := agreement_general h k
  have hp : 2^(q+3*k) * 4 ≤ 2^(2*k) * 2^(2*k) := by
    rw [show (4 : Nat) = 2^2 by decide, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem agreement {q : Nat} {F : Bits → Bits → Bool} (h : Talks q F)
    {k : Nat} (hk : q+2 ≤ k) :
    4 * W (2*k) (fun x => W (2*k) (fun y => if F x y = IL.dot x y then 1 else 0)) ≤
      3 * (2^(2*k) * 2^(2*k)) := by
  have hs := agreement_five_eighths h hk
  omega

end OWF.IP
