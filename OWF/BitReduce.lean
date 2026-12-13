import OWF.BitPoly

namespace OWF.BitGame

/-- The full distributional criterion can simulate any efficiently
    computed bit of the sampled preimage by postprocessing. -/
theorem of_close {g : Bits → Bits} (label : Bits → Bool) {A : Attack} {n k d : Nat}
    (hc : IL.Close g A k n d) :
    close g label n (coins k n) (fun y r => label (A (unary n,y,r))) (n^d) := by
  intro P
  have h := IL.close_symm hc (fun y z => P y (label z))
  unfold IL.sampled IL.real IL.hits IL.count W trials at h
  rw [Nat.mul_comm (2^(coins k n))] at h
  unfold actual pretend W
  simp only [sum_map_indicator]
  simpa only [sum_map_indicator] using Nat.le_of_lt h

theorem hard_implies {g : Bits → Bits} {label : Bits → Bool} {d : Nat}
    (hg : Poly g) (hl : Poly label) (h : Hard g label d) : ExistsOWF := by
  apply IL.far_iff.mp
  refine ⟨g,hg,d,fun A ha l => ?_⟩
  obtain ⟨M,hM⟩ := h (fun p => label (A p)) (hl.comp ha) l
  exact ⟨M,fun n hn hc => hM n hn (of_close label hc)⟩

theorem close_bands {g : Bits → Bits} {label : Bits → Bool}
    (hg : Poly g) (hl : Poly label) (h : ¬ExistsOWF) (d q : Nat) (hq : 1 ≤ q) :
    ∃ A : Test, Poly A ∧ ∃ k : Nat, ∀ M : Nat, ∃ m : Nat, M ≤ m ∧
      ∀ n : Nat, m ≤ n → n ≤ m^q →
        close g label n (coins k n) (fun y r => A (unary n,y,r)) (n^d) := by
  obtain ⟨B,hB,k,hk⟩ := IL.sampling_bands hg h d q hq
  refine ⟨fun p => label (B p),hl.comp hB,k,fun M => ?_⟩
  obtain ⟨m,hm,hc⟩ := hk M
  exact ⟨m,hm,fun n hn ht => of_close label (hc n hn ht)⟩

/-- A success rate at least 1-1/n on the bit-by-bit run forces
    the search inverter to succeed on more than half the trials. -/
theorem contradict_half {s z b c n : Nat} (hn : 3 ≤ n)
    (hall : n^2*(2^n*2^b) ≤ n^2*z + n*(2^n*2^b))
    (htransfer : z * 2^c ≤ s * 2^b)
    (hlow : 2*s ≤ 2^c * 2^n) : False := by
  have hhalf : 2*z ≤ 2^n*2^b := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^c from Nat.pow_pos (by decide))
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ htransfer)
    rw [← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hlow)
    exact Nat.le_of_eq (by ac_rfl)
  have hpos : 0 < 2^n*2^b := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hi := Nat.mul_le_mul_left (n^2) hhalf
  rw [Nat.mul_left_comm] at hi
  have hgap : 2*n < n^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hx := Nat.mul_lt_mul_of_pos_right hgap hpos
  rw [Nat.mul_assoc] at hx
  omega

end OWF.BitGame
