import Std

namespace OWF

private theorem linear_bound (m : Nat) (hm : 3 ≤ m) : 2 * m + 1 < 2 ^ m := by
  induction hm with
  | refl => decide
  | @step m hm ih =>
    rw [Nat.pow_succ]
    omega

/-- A fixed polynomial factor eventually fits strictly inside the exponential.
The induction halves the length, using one half to absorb the new factor of n
and the other for the induction hypothesis with a larger coefficient. -/
theorem exp_dominates_mul (c k : Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → c * n ^ k < 2 ^ n := by
  induction k generalizing c with
  | zero =>
    refine ⟨c, fun n h => ?_⟩
    rw [Nat.pow_zero, Nat.mul_one]
    exact Nat.lt_of_le_of_lt h Nat.lt_two_pow_self
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih (c * 3 ^ k)
    refine ⟨2 * N + 6, fun n h => ?_⟩
    have hn : n < 2 ^ (n / 2) :=
      Nat.lt_of_le_of_lt (by omega : n ≤ 2 * (n / 2) + 1)
        (linear_bound (n / 2) (by omega))
    have hp : n ^ k ≤ (3 * (n / 2)) ^ k := Nat.pow_le_pow_left (by omega) _
    calc
      c * n ^ (k + 1) = (c * n ^ k) * n := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (c * (3 * (n / 2)) ^ k) * n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
      _ = (c * 3 ^ k * (n / 2) ^ k) * n := by rw [Nat.mul_pow, ← Nat.mul_assoc c (3 ^ k)]
      _ < 2 ^ (n / 2) * 2 ^ (n / 2) :=
        Nat.mul_lt_mul_of_lt_of_lt (hN _ (by omega)) hn
      _ ≤ 2 ^ n := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)

theorem exp_dominates (k : Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → 2 * n ^ k < 2 ^ n :=
  exp_dominates_mul 2 k

end OWF
