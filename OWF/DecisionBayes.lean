import OWF.DecisionGame

namespace OWF.DecisionGame

/-- Exhaustive Bayes classifier for a uniform n-bit source. Ties, including
observations with no preimages, are resolved in favor of true. -/
def bayes (g : Bits → Bits) (label : Bits → Bool) (n : Nat) (y : Bits) : Bool :=
  let xs := IL.fiber g n y
  decide (xs.length ≤ 2 * IL.count xs label)

private theorem partition (xs : List Bits) (label : Bits → Bool) :
    IL.count xs label + IL.count xs (fun x => !(label x)) = xs.length := by
  unfold IL.count
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : label x <;> simp [List.filter_cons,h] <;> omega

private theorem fiber_score (g : Bits → Bits) (label : Bits → Bool)
    (n : Nat) (L : Bits → Bool) (y : Bits) :
    IL.total (IL.fiber g n y) (fun x => if L (g x) = label x then 1 else 0) =
      if L y then IL.count (IL.fiber g n y) label
      else IL.count (IL.fiber g n y) (fun x => !(label x)) := by
  have he : IL.total (IL.fiber g n y) (fun x => if L (g x) = label x then 1 else 0) =
      IL.total (IL.fiber g n y) (fun x => if L y = label x then 1 else 0) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [of_decide_eq_true (List.mem_filter.mp hx).2]
  rw [he]
  cases h : L y <;> simp only [Bool.false_eq_true,↓reduceIte,IL.count,IL.total] <;>
    rw [← sum_map_indicator] <;>
    apply congrArg List.sum <;> apply List.map_congr_left <;>
    intro x _ <;> cases label x <;> rfl

/-- Maximization over all classifiers reduces to separate majority votes
on each fiber of the public observation. -/
theorem bayes_max (g : Bits → Bits) (label : Bits → Bool) (n : Nat) (L : Bits → Bool) :
    score g label n L ≤ score g label n (bayes g label n) := by
  unfold score
  rw [BitGame.by_fiber g,BitGame.by_fiber g]
  apply sum_map_mono
  intro y _
  rw [fiber_score,fiber_score,bayes]
  have h := partition (IL.fiber g n y) label
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

/-- One finite comparison replaces the universal quantifier over decision rules. -/
theorem competitive_iff_bayes (g : Bits → Bits) (label : Bits → Bool) (n b : Nat)
    (A : Bits → Bits → Bool) (D : Nat) :
    competitive g label n b A D ↔
      D * (score g label n (bayes g label n) * 2^b) ≤ D * played g label n b A + 2^n * 2^b := by
  constructor
  · exact fun h => h _
  · intro h L
    exact Nat.le_trans (Nat.mul_le_mul_left D
      (Nat.mul_le_mul_right _ (bayes_max g label n L))) h

end OWF.DecisionGame
