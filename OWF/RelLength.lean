import OWF.RelModel

namespace OWF.Rel

/-- Convert a clock exponent on encoded requests to one on source lengths. -/
def exponent (l k : Nat) := (k+5)*l

theorem fit (l k n : Nat) (y r : Bits) (hy : y.length = n+n) (hr : r.length = coins k n) :
    coins l (Univ.request (unary n) y r).length ≤ (n+2)^(exponent l k) := by
  rw [exponent, Nat.pow_mul]
  unfold coins
  apply Nat.pow_le_pow_left
  have h₁ : coins k n ≤ (n+2)^(k+1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  have h₂ : n+2 ≤ (n+2)^(k+1) := Nat.le_pow (Nat.succ_pos k)
  have h₃ : 16 ≤ (n+2)^4 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 4
  rw [show k+5 = (k+1)+4 by omega, Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ h₃)
  simp only [Univ.request, joinB_length, unary_length, hy, hr]
  omega

end OWF.Rel
