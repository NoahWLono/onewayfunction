import OWF.Regularity

/-! Numerical counterexample to an inference from the regularity law.
This sequence is defined independently of the cryptographic threshold.
It does not represent the success probabilities of any proposed function. -/

namespace OWF.Univ.Control

/-- Reset the budget at n to the sentinel budget (n+2)^(n+1) exactly
when the preceding budget is smaller than n. Otherwise hold it fixed. -/
def budget : Nat → Nat
  | 0 => 2
  | n+1 => if budget n < n+1 then (n+1+2)^(n+1+1) else budget n

private theorem budget_large (n : Nat) : n ≤ budget n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [budget]
    split
    · exact Nat.le_trans (by omega) (Nat.le_pow (by omega))
    · omega

private theorem budget_mono {m n : Nat} (h : m ≤ n) : budget m ≤ budget n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    apply Nat.le_trans ih
    rw [budget.eq_2]
    split
    · exact Nat.le_trans (by omega) (Nat.le_pow (by omega))
    · exact Nat.le_refl _

private theorem budget_small (n : Nat) : budget n ≤ (n+2)^(n+1) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [budget]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans ih (Nat.le_trans (Nat.pow_le_pow_left (by omega : n+2 ≤ n+1+2) _)
        (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem held (n : Nat) : budget (budget n) = budget n := by
  have h (j : Nat) (hj : n ≤ j) (hk : j ≤ budget n) : budget j = budget n := by
    induction hj with
    | refl => rfl
    | @step i _ ih =>
      rw [budget,ih (by omega),if_neg (by omega)]
  exact h _ (budget_large n) (Nat.le_refl _)

/-- Round a budget up to an exponent, with a supplied upper limit. -/
private def exponent (n b : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if b ≤ (n+2)^j then exponent n b j else j+1

private theorem round_spec (n b j : Nat) (h : b ≤ (n+2)^j) (hb : 0 < b) :
    exponent n b j ≤ j ∧ b ≤ (n+2)^(exponent n b j) ∧
      (n+2)^(exponent n b j) ≤ b*(n+2) := by
  induction j with
  | zero =>
    rw [exponent]
    exact ⟨Nat.le_refl _,h, by rw [Nat.pow_zero]; exact Nat.mul_pos hb (by omega)⟩
  | succ j ih =>
    rw [exponent]
    split
    · next h' =>
      obtain ⟨hj,hlo,hhi⟩ := ih h'
      exact ⟨by omega,hlo,hhi⟩
    · next h' =>
      refine ⟨Nat.le_refl _,h,?_⟩
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_of_not_ge h'))

private theorem budget_pos (n : Nat) : 0 < budget n :=
  Nat.lt_of_lt_of_le (show 0 < budget 0 by decide) (budget_mono (Nat.zero_le _))

/-- Independent comparison sequence. Its exponents are floored at three
after the first two lengths. -/
def spikes (n : Nat) : Nat :=
  if n = 0 then 0 else max (min 3 (n+1)) (exponent n (budget n) (n+1))

theorem spikes_bound (n : Nat) : spikes n ≤ n+1 := by
  have := (round_spec _ _ _ (budget_small n) (budget_pos n)).1
  unfold spikes
  split <;> omega

theorem spikes_floor (n : Nat) (hn : 2 ≤ n) : 2 < spikes n := by
  unfold spikes
  split <;> omega

private theorem dominates_budget (n : Nat) (hn : 0 < n) :
    budget n ≤ (n+2)^(spikes n) := by
  apply Nat.le_trans (round_spec _ _ _ (budget_small n) (budget_pos n)).2.1
  unfold spikes
  rw [if_neg (by omega)]
  exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)

/-- A stronger comparison than the polynomial-gap law, for all m ≤ n. -/
theorem spikes_regular (m n : Nat) (hm : m ≤ n) :
    (m+2)^(spikes m) ≤ (n+2)^(spikes n+1) := by
  by_cases hz : m = 0
  · rw [hz,show spikes 0 = 0 by rfl,Nat.pow_zero]
    exact Nat.pow_pos (by omega)
  have hn : 0 < n := by omega
  have hlarge : min 3 (n+1) ≤ spikes n := by
    unfold spikes
    rw [if_neg (by omega)]
    exact Nat.le_max_left _ _
  by_cases h : spikes m ≤ min 3 (m+1)
  · exact Nat.le_trans (Nat.pow_le_pow_left (by omega : m+2 ≤ n+2) _)
      (Nat.pow_le_pow_right (by omega) (by omega))
  have he : spikes m = exponent m (budget m) (m+1) := by
    unfold spikes at *
    rw [if_neg hz] at h ⊢
    omega
  rw [he]
  have hstrict := (round_spec _ _ _ (budget_small m) (budget_pos m)).2.2
  rw [Nat.pow_succ]
  exact Nat.le_trans hstrict (Nat.mul_le_mul
    (Nat.le_trans (budget_mono hm) (dominates_budget n hn)) (by omega))

/-- Every current budget will become a length with exponent three.
The next length immediately reaches the sentinel. -/
theorem spikes_adjacent (n : Nat) (hn : 2 ≤ n) :
    spikes (budget n) = 3 ∧ spikes (budget n + 1) = budget n + 2 := by
  have hL := budget_large n
  have hLo := held n
  constructor
  · have hce (j : Nat) : exponent (budget n) (budget n) j ≤ 1 := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        rw [exponent]
        split
        · exact ih
        · next hbad =>
          by_cases hj : j = 0
          · omega
          · exact False.elim (hbad (Nat.le_trans (by omega) (Nat.le_pow (by omega))))
    unfold spikes
    rw [if_neg (by omega),hLo]
    have := hce (budget n+1)
    omega
  · have hhi := dominates_budget (budget n+1) (by omega)
    rw [budget.eq_2, hLo, if_pos (by omega)] at hhi
    have hmax := spikes_bound (budget n+1)
    by_cases hlt : spikes (budget n+1) ≤ budget n+1
    · have hbad := Nat.le_trans hhi (Nat.pow_le_pow_right (by omega) hlt)
      rw [Nat.pow_succ] at hbad
      have hx : 0 < (budget n+1+2)^(budget n+1) := Nat.pow_pos (by omega)
      have := Nat.mul_le_mul_left ((budget n+1+2)^(budget n+1))
        (show 2 ≤ budget n+1+2 by omega)
      omega
    · omega

/-- The upper bound, eventual floor, regularity, and even arbitrarily late
sentinel values together do not force divergence of a numerical sequence. -/
theorem counterexample :
    (∀ n : Nat, spikes n ≤ n+1) ∧
    (∀ n : Nat, 2 ≤ n → 2 < spikes n) ∧
    (∀ m n : Nat, m ≤ n → (m+2)^(spikes m) ≤ (n+2)^(spikes n+1)) ∧
    (∀ N : Nat, ∃ n : Nat, N ≤ n ∧ spikes n = n+1) ∧
    ¬(∀ b : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → b < spikes n) := by
  refine ⟨spikes_bound,spikes_floor,spikes_regular,fun N => ?_,fun h => ?_⟩
  · have := budget_large (N+2)
    exact ⟨budget (N+2)+1,by omega,(spikes_adjacent (N+2) (by omega)).2⟩
  · obtain ⟨N,hN⟩ := h 3
    have := budget_large (N+2)
    have hgt := hN (budget (N+2)) (by omega)
    rw [(spikes_adjacent (N+2) (by omega)).1] at hgt
    omega

end OWF.Univ.Control
