import OWF.Security

namespace OWF.Univ

/-- Consecutive polynomial windows cover every length past the first one. -/
theorem cover (e t n : Nat) (he : 1 ≤ e) (hn : (t+2)^e ≤ n) :
    ∃ m : Nat, t ≤ m ∧ (m+2)^e ≤ n ∧ n < (m+3)^e := by
  induction hn with
  | refl =>
    exact ⟨t, Nat.le_refl _, Nat.le_refl _, Nat.pow_lt_pow_left (by omega) (by omega)⟩
  | @step n _ ih =>
    obtain ⟨m, hm, hlo, hhi⟩ := ih
    by_cases hnext : n+1 < (m+3)^e
    · exact ⟨m, hm, Nat.le.step hlo, hnext⟩
    · have heq : n.succ = (m+3)^e := by omega
      refine ⟨m+1, Nat.le.step hm, ?_, ?_⟩
      · rw [heq]
        exact Nat.le_refl _
      · rw [heq]
        exact Nat.pow_lt_pow_left (by omega) (by omega)

/-- A polynomial change of length preserves negligible inversion probability
    when a single efficient attack handles each entire polynomial window. -/
theorem transport {f g : Bits → Bits} (hf : Secure f)
    (h : ∀ A : Attack, Poly A → ∀ k, ∃ B : Attack, Poly B ∧ ∃ l e i : Nat, 1 ≤ e ∧
      ∀ m n : Nat, i ≤ m → (m+2)^e ≤ n → n ≤ (m+3)^e →
        successes g A k n * trials l m ≤ successes f B l m * trials k n) :
    Secure g := by
  intro A hA k d
  obtain ⟨B, hB, l, e, i, he, hr⟩ := h A hA k
  obtain ⟨N, hN⟩ := hf B hB l (2*e*d)
  let t := max 3 (max i N)
  refine ⟨(t+2)^e, ?_⟩
  intro n hn
  obtain ⟨m, hm, hlo, hhi⟩ := cover e t n he hn
  unfold t at hm
  have hscale : n^d ≤ m^(2*e*d) := by
    have hsq : m+3 ≤ m^2 := by
      rw [Nat.pow_two]
      have := Nat.mul_le_mul_left m (show 2 ≤ m by omega)
      omega
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_trans (Nat.le_of_lt hhi) (Nat.pow_le_pow_left hsq e)) d
  have ht : 0 < trials k n := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  apply Nat.lt_of_mul_lt_mul_right (a := trials l m)
  calc
    n^d * successes g A k n * trials l m =
        n^d * (successes g A k n * trials l m) := Nat.mul_assoc _ _ _
    _ ≤ m^(2*e*d) * (successes f B l m * trials k n) :=
        Nat.mul_le_mul hscale (hr m n (by omega) hlo (Nat.le_of_lt hhi))
    _ = m^(2*e*d) * successes f B l m * trials k n := (Nat.mul_assoc _ _ _).symm
    _ < trials l m * trials k n := Nat.mul_lt_mul_of_pos_right (hN m (by omega)) ht
    _ = trials k n * trials l m := Nat.mul_comm _ _

end OWF.Univ
