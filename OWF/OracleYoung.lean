import OWF.Exclusion

namespace OWF.Oracle

private theorem double_product (a b : Nat) : 2*a*b ≤ a^2+b^2 := by
  have aux (x y : Nat) (h : x ≤ y) : 2*x*y ≤ x^2+y^2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm d x]
    omega
  rcases Nat.le_total a b with h | h
  · exact aux a b h
  · rw [Nat.mul_right_comm, Nat.add_comm]
    exact aux b a h

/-- Young's inequality with integer weights. The zero-weight case forces
zero contribution and needs no division. -/
private theorem weighted_term (B K k L S : Nat) (hb : 0 < B)
    (h : B * k^2 ≤ 2*L*S) : (2*B*K)*k ≤ K^2*L + (2*B)*S := by
  by_cases hz : L = 0
  · have hk : k = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      have := Nat.mul_pos hb (Nat.pow_pos (n := 2) hp)
      simp only [hz, Nat.mul_zero, Nat.zero_mul] at h
      omega
    simp [hk]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  calc
    L * (2*B*K*k) = 2*(K*L)*(B*k) := by ac_rfl
    _ ≤ (K*L)^2 + (B*k)^2 := double_product _ _
    _ = (K*L)^2 + B*(B*k^2) := by simp only [Nat.pow_two]; ac_rfl
    _ ≤ (K*L)^2 + B*(2*L*S) := Nat.add_le_add_left (Nat.mul_le_mul_left B h) _
    _ = L * (K^2*L + (2*B)*S) := by rw [Nat.mul_add]; simp only [Nat.pow_two]; ac_rfl

/-- A weighted Cauchy–Schwarz estimate for natural-number counts. The
weights may vanish and list entries may repeat. -/
theorem weighted_bound {α : Type} (ys : List α) (k L S : α → Nat) (B : Nat)
    (hb : 0 < B) (hL : (ys.map L).sum ≤ B)
    (h : ∀ y ∈ ys, B * (k y)^2 ≤ 2 * L y * S y) :
    ((ys.map k).sum)^2 ≤ 2 * (ys.map S).sum := by
  let K := (ys.map k).sum
  have hsum := sum_map_mono ys (f := fun y => (2*B*K)*k y)
    (g := fun y => K^2*L y + (2*B)*S y)
    (fun y hy => weighted_term B K _ _ _ hb (h y hy))
  rw [sum_map_add, Diagonal.mul_sum, Diagonal.mul_sum, Diagonal.mul_sum] at hsum
  have ht : 2*(B*K^2) ≤ B*K^2 + B*(2*(ys.map S).sum) := by
    calc
      2*(B*K^2) = 2*B*K*(ys.map k).sum := by unfold K; rw [Nat.pow_two]; ac_rfl
      _ ≤ K^2 * (ys.map L).sum + (2*B)*(ys.map S).sum := hsum
      _ ≤ K^2 * B + (2*B)*(ys.map S).sum := Nat.add_le_add_right (Nat.mul_le_mul_left _ hL) _
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left (by change B * K^2 ≤ _; omega) hb

end OWF.Oracle
