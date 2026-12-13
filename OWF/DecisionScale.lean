import OWF.DecisionEquiv
import OWF.ULocal

namespace OWF.DecisionGame

/-- An inner scale large enough for a difference block also dominates every
admissible query budget. Both outer square-root rounding steps are included. -/
theorem scales : ∃ p M : Nat, 1 ≤ p ∧ ∀ N q : Nat, M ≤ N → q^p ≤ N →
    ∃ m n i t : Nat, 8 ≤ m ∧ m^2 ≤ n ∧ n < (m+1)^2 ∧
      4 ≤ n ∧ n^2 ≤ N ∧ N < (n+1)^2 ∧ 8*n^5 ≤ 2^n ∧
      i < m ∧ t < m ∧ q < t ∧ Univ.offset i t + t ≤ m ∧
      ∀ x : Bits, x.length = t → VM.eval (unary m,unary i,x) = diff x := by
  obtain ⟨i,d,heval⟩ := VM.eval_complete (VM.compile poly_diff)
  obtain ⟨K,hK⟩ := Univ.offset_bound i
  obtain ⟨L,hL⟩ := exp_dominates_mul 8 5
  let e := d + 8
  have he : 1 ≤ e := by unfold e; omega
  let j := K + 3
  let m₀ := max (8+i) ((j+2)^e)
  let n₀ := max (4+L) (m₀^2)
  refine ⟨((2*e)*2)*2, n₀^2, by omega, ?_⟩
  intro N q hN hq
  obtain ⟨n,hn,lo,hi⟩ := Amp.cover 0 n₀ N hN
  obtain ⟨m,hm,hlo,hhi⟩ := Amp.cover 0 m₀ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  obtain ⟨t,ht,tlo,thi⟩ := Univ.cover e j m he (Nat.le_trans (Nat.le_max_right _ _) hm)
  have hn' : 4 + L ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hm' : 8 + i ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
  have ht' : K + 3 ≤ t := ht
  have htm : t + 2 ≤ m := Nat.le_trans (Nat.le_pow he) tlo
  have htq : q < t := by
    have hsq : t + 3 ≤ t^2 := by
      rw [Nat.pow_two]
      have := Nat.mul_le_mul_left t (by omega : 2 ≤ t)
      omega
    have bound : N < t^(((2*e)*2)*2) := by
      rw [Nat.pow_mul t ((2*e)*2), Nat.pow_mul t (2*e), Nat.pow_mul t 2]
      apply Nat.lt_of_lt_of_le hi
      apply Nat.pow_le_pow_left
      apply Nat.le_trans (Nat.succ_le_of_lt hhi)
      apply Nat.pow_le_pow_left
      exact Nat.le_trans (Nat.succ_le_of_lt thi) (Nat.pow_le_pow_left hsq e)
    exact Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt bound
      (Nat.le_trans (Nat.pow_le_pow_left h _) hq))
  have room := Nat.le_trans (hK t (by omega)) (Nat.le_trans
    (Nat.pow_le_pow_right (by omega : 0 < t+2) (by unfold e; omega : 8 ≤ e)) tlo)
  refine ⟨m,n,i,t,by omega,hlo,hhi,by omega,lo,hi,Nat.le_of_lt (hL n (by omega)),
    by omega,by omega,htq,room,?_⟩
  intro x hx
  apply heval
  rw [hx]
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by unfold e; omega : d ≤ e)) tlo

end OWF.DecisionGame
