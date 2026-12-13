import OWF.UCount

namespace OWF

/-- Extending a tape by unused bits duplicates every successful input
    and tape pair at least once per possible extension. -/
theorem tape_domination (f : Bits → Bits) (A B : Attack) (k l n : Nat) (hk : k ≤ l)
    (h : ∀ (x r s : Bits), x.length = n → r.length = coins k n →
      s.length = coins l n - coins k n → wins f A n r (f x) = true →
      wins f B n (r ++ s) (f x) = true) :
    2 ^ (coins l n - coins k n) * successes f A k n ≤ successes f B l n := by
  have hc : coins k n ≤ coins l n := Nat.pow_le_pow_right (by omega) hk
  apply slice_transfer f f A B k l n n 0 0 _ (by omega) (by omega)
  intro x u v r s hx hu hv hr hs
  have he : u = [] := List.length_eq_zero_iff.mp hu
  have he' : v = [] := List.length_eq_zero_iff.mp hv
  simpa [he, he'] using h x r s hx hr hs

/-- A half-success upper bound for the dominating attack transfers
    to the attack on a shorter tape without rounding. -/
theorem half_transfer (f : Bits → Bits) (A B : Attack) (k l n : Nat) (hk : k ≤ l)
    (h : ∀ (x r s : Bits), x.length = n → r.length = coins k n →
      s.length = coins l n - coins k n → wins f A n r (f x) = true →
      wins f B n (r ++ s) (f x) = true)
    (hb : 2 * successes f B l n ≤ trials l n) :
    2 * successes f A k n ≤ trials k n := by
  have hc : coins k n ≤ coins l n := Nat.pow_le_pow_right (by omega) hk
  let t := 2 ^ (coins l n - coins k n)
  have ht : t * trials k n = trials l n := by
    unfold t trials
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hc]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t from Nat.pow_pos (by decide))
  rw [ht, Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (tape_domination f A B k l n hk h)) hb

end OWF
