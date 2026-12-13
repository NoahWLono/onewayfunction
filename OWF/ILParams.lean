import OWF.ILBase

namespace OWF.IL

private theorem round_pow {a b : Nat} (ha : 0 < a) (hb : a ≤ 2^b) :
    ∃ j, j ≤ b ∧ a ≤ 2^j ∧ 2^j ≤ 2*a := by
  induction b with
  | zero => exact ⟨0,Nat.le_refl _,hb,by simp; omega⟩
  | succ b ih =>
    by_cases h : a ≤ 2^b
    · obtain ⟨j,hj,hl,hu⟩ := ih h
      exact ⟨j,Nat.le.step hj,hl,hu⟩
    · exact ⟨b+1,Nat.le_refl _,hb,by rw [Nat.pow_succ]; omega⟩

/-- A hash length within the sweep covers the product of the fiber size
    and the desired overhead, with at most a factor of two for rounding. -/
theorem critical {n s D : Nat} (hs : 0 < s) (hs' : s ≤ 2^n) (hd : 4 ≤ D) (hd' : D ≤ 2^n) :
    ∃ j, j ≤ 2*n ∧ D*s ≤ 2^j ∧ 2^j ≤ 2*D*s := by
  rw [Nat.mul_assoc]
  apply round_pow (Nat.mul_pos (by omega) hs)
  rw [Nat.two_mul,Nat.pow_add]
  exact Nat.mul_le_mul hd' hs'

/-- A single polynomial retry count drives the probability of missing
    any event of mass at least 1/(4D) below 1/D. -/
theorem params (d : Nat) :
    ∃ e w M : Nat, ∀ n : Nat, M ≤ n →
      let D := n^(d+2)
      4 ≤ D ∧ D ≤ 2^n ∧ 4*n^d < D-2 ∧ D^3*(2*n+1) ≤ n^w ∧
        ∀ z b : Nat, z ≤ 2^b → 2^b ≤ 4*D*z →
          D * (2^b - z)^((n+2)^e) ≤ (2^b)^((n+2)^e) := by
  obtain ⟨L,hL⟩ := exp_dominates (d+2)
  obtain ⟨K,hK⟩ := Amp.repeat_decay (d+2) (d+3)
  refine ⟨d+3+1,(d+2)*3+2,max 4 (max L K),fun n hn => ?_⟩
  have h4 : 4 ≤ n := by omega
  have h16 : 16 ≤ n^2 := Nat.pow_le_pow_left h4 2
  have hpos : 0 < n^d := Nat.pow_pos (by omega)
  have hbig : 16*n^d ≤ n^(d+2) := by
    rw [Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ h16
  have hex := hL n (by omega)
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · rw [Nat.pow_add n ((d+2)*3), Nat.pow_mul]
    apply Nat.mul_le_mul_left
    have ht := Nat.mul_le_mul_right n h4
    rw [Nat.pow_two]
    omega
  · intro z b hz hu
    have hscale : 4*n^(d+2) ≤ n^(d+3) := by
      rw [Nat.pow_succ, Nat.mul_comm 4]
      exact Nat.mul_le_mul_left _ h4
    have hprob : 2^b ≤ n^(d+3)*(2^b-(2^b-z)) := by
      rw [Nat.sub_sub_self hz]
      exact Nat.le_trans hu (Nat.mul_le_mul_right _ hscale)
    refine Nat.le_trans ?_ (hK n (by omega) _ _ (Nat.pow_pos (by decide)) hprob)
    exact Nat.mul_le_mul_right _ (by omega)

end OWF.IL
