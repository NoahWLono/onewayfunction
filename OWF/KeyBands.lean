import OWF.KeyCriterion
import OWF.Bands

/-! Simultaneous inversion for all sufficiently short public keys.
The key can vary arbitrarily across lengths and can be selected with
knowledge of the inverter and its tape exponent. -/

namespace OWF.Keys

theorem codeAt_size (k : Nat) : 2^(codeAt k).length ≤ k+1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hz : k = 0
    · subst k; exact Nat.le_refl _
    let j := (k-1)/2
    have hj := ih j (by unfold j; omega)
    have he : k = j+j+1 ∨ k = j+j+2 := by unfold j; omega
    rcases he with he | he
    · rw [he,(codeAt_pair j).1,List.length_cons,Nat.pow_succ]
      omega
    · rw [he,(codeAt_pair j).2,List.length_cons,Nat.pow_succ]
      omega

private theorem header_scale {a : Bits} {m : Nat} (d : Nat) (hm : 2 ≤ m)
    (ha : 2^a.length ≤ m^2) :
    m^d * 2^(2*a.length+1) ≤ (m^2)^(d+5) := by
  apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.le_pow (by decide : 0 < 2)) _)
  rw [Nat.pow_add m d, Nat.pow_succ 2, Nat.mul_comm 2 a.length, Nat.pow_mul]
  apply Nat.mul_le_mul_left
  have hs := Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) hm
  rw [← Nat.pow_mul m 2 2, ← Nat.pow_succ m] at hs
  exact hs

private theorem error_scaled {s u v t a b c : Nat} (hv : 0 < v)
    (h : s*v ≤ b*t*u) (ht : c*t < v) (hc : a*b ≤ c) : a*s ≤ u := by
  apply Nat.le_of_mul_le_mul_right _ hv
  calc
    a*s*v = a*(s*v) := Nat.mul_assoc _ _ _
    _ ≤ a*(b*t*u) := Nat.mul_le_mul_left _ h
    _ = a*b*t*u := by simp only [Nat.mul_assoc]
    _ ≤ c*t*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ ≤ v*u := Nat.mul_le_mul_right _ (Nat.le_of_lt ht)
    _ = u*v := Nat.mul_comm _ _

/-- Under nonexistence, one polynomial-time keyed attacker has error
at most m^(-d) on every key with 2^|a| ≤ m^2 throughout infinitely many
common intervals [n,n^q]. No key or interval is built into the attacker. -/
theorem good_keys {F : Bits × Bits → Bits} (hf : Poly F) (h : ¬ExistsOWF)
    (d q : Nat) (hq : 1 ≤ q) :
    ∃ B : KeyAttack, Poly B ∧ ∃ l : Nat, ∀ M : Nat, ∃ n : Nat, M ≤ n ∧
      ∀ m : Nat, n ≤ m → m ≤ n^q → ∀ a : Bits, 2^a.length ≤ m^2 →
        m^d * W m (Amp.failures (row F a) (applyKey B a) l m) ≤ trials l m := by
  obtain ⟨A,k,hA,hbands⟩ := Univ.common_bands h (q*2) (d+5) (by omega) (by omega)
    [packed F] (fun f hmem => by simpa only [List.mem_singleton.mp hmem] using poly_packed hf)
  obtain ⟨B,hB,l,hred⟩ := reduce hf (hA (packed F) (by simp)) (k (packed F))
  obtain ⟨K,hK⟩ := exp_dominates_mul 1 2
  refine ⟨B,hB,l,fun M => ?_⟩
  obtain ⟨n,hn,hgood⟩ := hbands (max 4 (max K M))
  refine ⟨n,by omega,fun m hm hmn a ha => ?_⟩
  have hpow : n ≤ m^2 := Nat.le_trans hm (Nat.le_pow (by decide))
  have hpow' : m^2 ≤ n^(q*2) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hmn _
  have herr := hgood (m^2) hpow hpow' (packed F) (by simp)
  have hsum := Amp.failure_sum (packed F) (A (packed F)) (k (packed F)) (m^2)
  rw [← hsum, Nat.add_sub_cancel_right, hsum] at herr
  have hhi : m^2 < (m+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  obtain ⟨htape,hw⟩ := hred m (m^2) (Nat.le_refl _) hhi
  have hfit : m + (2*a.length + 1) ≤ m^2 := by
    have hv := hK m (by omega)
    rw [Nat.one_mul] at hv
    have hs : a.length < m := Nat.lt_of_not_ge fun hle =>
      Nat.not_le.mpr hv (Nat.le_trans (Nat.pow_le_pow_right (by omega) hle) ha)
    rw [Nat.pow_two]
    have := Nat.mul_le_mul_left m (show 4 ≤ m by omega)
    omega
  have hfails := failure_bound F (A (packed F)) B (k (packed F)) l (m^2) m a
    hfit htape (hw a)
  exact error_scaled (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    hfails herr (header_scale d (by omega) ha)

end OWF.Keys
