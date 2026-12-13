import OWF.WAvoid

namespace OWF.Amp

private theorem sum_budget (f : Nat → Nat) (t q T : Nat)
    (h : ∀ i, i < t → q*t * f i ≤ T) :
    q * ((List.range t).map f).sum ≤ T := by
  cases t with
  | zero => simp
  | succ t =>
    obtain ⟨i,hi,hm⟩ := exists_maximizer (List.range (t+1)) f
      (List.ne_nil_of_length_pos (by simp))
    have hs := sum_map_le_length_mul _ f (f i) hm
    rw [List.length_range] at hs
    exact Nat.le_trans (Nat.mul_le_mul_left q hs)
      (by rw [← Nat.mul_assoc]; exact h i (List.mem_range.mp hi))

/-- Average the union bound over all random tapes. The avoid term
    consumes strictly less than half the total budget. The other half
    is shared equally among the t bad-block events. -/
theorem random_union (bad : Bits → Bool) (g : Bits → Bits) (A : Attack) (m t n k L : Nat)
    (ha : 2*L * ((words n).filter (avoids bad m t)).length < 2^n)
    (h : ∀ i, i < t → 2*L*t * W (coins k n) (fun r =>
      ((words n).filter (fun z => wins g A n r (g z) && bad (block m i z))).length) ≤
      trials k n) :
    L * successes g A k n < trials k n := by
  let a := ((words n).filter (avoids bad m t)).length
  let event := fun (r : Bits) (i : Nat) =>
    ((words n).filter (fun z => wins g A n r (g z) && bad (block m i z))).length
  let total := fun i => W (coins k n) (fun r => event r i)
  have hsum : successes g A k n ≤
      2^(coins k n) * a + ((List.range t).map total).sum := by
    have hu := sum_map_mono (words (coins k n))
      (f := hits g A n)
      (g := fun r => a + ((List.range t).map (event r)).sum)
      (fun r _ => union_bound bad (fun z => wins g A n r (g z)) m t n)
    rw [sum_map_add, sum_map_comm _ _ event, List.map_const',
      List.sum_replicate_nat, words_length] at hu
    exact hu
  have havoid : 2*L * (2^(coins k n) * a) < trials k n := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (by decide))
  have hevents := sum_budget total t (2*L) (trials k n) h
  have htotal := Nat.mul_le_mul_left (2*L) hsum
  rw [Nat.mul_add, Nat.mul_assoc 2 L (successes g A k n)] at htotal
  omega

end OWF.Amp
