import OWF.Asymptotic

namespace OWF.Amp

/-! Integer bounds for repeated trials. All arguments are on counts;
no real-valued probabilities or limits enter these estimates. -/

/-- A denominator-cleared Bernoulli inequality. -/
private theorem bernoulli {a b : Nat} (hab : a ≤ b) (t : Nat) :
    (b + t * (b-a)) * a^t ≤ b * b^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    let z := b + t * (b-a)
    have hz : a ≤ z := by unfold z; omega
    have step : (z + (b-a)) * a ≤ z * b := by
      rw [Nat.add_mul, Nat.mul_comm (b-a)]
      calc
        _ ≤ z * a + z * (b-a) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hz) _
        _ = z * b := by rw [← Nat.mul_add, Nat.add_sub_of_le hab]
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ]
    calc
      _ = ((z + (b-a)) * a) * a^t := by unfold z; ac_rfl
      _ ≤ (z * b) * a^t := Nat.mul_le_mul_right _ step
      _ = (z * a^t) * b := Nat.mul_right_comm _ _ _
      _ ≤ b * b^t * b := Nat.mul_le_mul_right _ ih
      _ = b * (b^t * b) := Nat.mul_assoc _ _ _

private theorem below {a b t : Nat} (h : b ≤ t * (b-a)) (hb : 0 < b) : a < b := by
  by_cases ha : b ≤ a
  · rw [Nat.sub_eq_zero_of_le ha, Nat.mul_zero] at h
    omega
  · omega

/-- At least 1/t probability of a hit implies at most 1/2 probability
    of avoiding it in t independent trials. -/
theorem halves {a b t : Nat} (h : b ≤ t * (b-a)) (hb : 0 < b) :
    2 * a^t ≤ b^t := by
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    2 * a^t * b = (b+b) * a^t := by rw [← Nat.two_mul]; ac_rfl
    _ ≤ (b + t * (b-a)) * a^t := Nat.mul_le_mul_right _ (by omega)
    _ ≤ b * b^t := bernoulli (Nat.le_of_lt (below h hb)) _
    _ = b^t * b := Nat.mul_comm _ _

/-- Each complete block of t trials yields another factor 1/2.
    Any additional trials can only decrease the avoidance probability. -/
private theorem blocks {a b t k p c : Nat} (h : b ≤ t * (b-a)) (hb : 0 < b)
    (hsize : t*k ≤ p) (hc : c < 2^k) : c * a^p < b^p := by
  have hblocks : 2^k * a^(t*k) ≤ b^(t*k) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (halves h hb) _
  have he : 2^k * a^p ≤ b^p := by
    have hrem := Nat.pow_le_pow_left (Nat.le_of_lt (below h hb)) (p - t*k)
    have hi := Nat.mul_le_mul hblocks hrem
    rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le hsize] at hi
    exact hi
  by_cases hz : a^p = 0
  · rw [hz, Nat.mul_zero]
    exact Nat.pow_pos hb
  · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (by omega)) he

/-- With an initial hit probability of at least 1/(2m^w), the probability
    of avoiding the hit in m^(w+1) trials is eventually below 1/(2m^d). -/
theorem avoid_decay (w d : Nat) :
    ∃ N, ∀ m : Nat, N ≤ m → ∀ a b : Nat, 0 < b → b ≤ (2*m^w) * (b-a) →
      2 * m^d * a^(m^(w+1)) < b^(m^(w+1)) := by
  obtain ⟨N, hN⟩ := exp_dominates_mul (2 * 3^d) d
  refine ⟨2*N + 2, ?_⟩
  intro m hm a b hb h
  apply blocks (k := m/2) h hb
  · rw [Nat.pow_succ, Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  · calc
      2 * m^d ≤ 2 * (3 * (m/2))^d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2 * 3^d * (m/2)^d := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ < 2^(m/2) := hN _ (by omega)

/-- A retry budget of (m+2)^(d+1) drives the probability of missing an
    event of probability at least 1/m^d down to at most 1/(2m^w). -/
theorem repeat_decay (w d : Nat) :
    ∃ N, ∀ m : Nat, N ≤ m → ∀ a b : Nat, 0 < b → b ≤ m^d * (b-a) →
      2 * m^w * a^((m+2)^(d+1)) ≤ b^((m+2)^(d+1)) := by
  obtain ⟨N, hN⟩ := exp_dominates w
  refine ⟨N, ?_⟩
  intro m hm a b hb h
  apply Nat.le_of_lt
  apply blocks h hb _ (hN m hm)
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_left (by omega) _

end OWF.Amp
