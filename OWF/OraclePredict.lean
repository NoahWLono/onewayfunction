import OWF.OraclePick
import OWF.OracleYoung
import OWF.BitBias

namespace OWF.Oracle
open BitGame

/-- Number of exact forward predictions, with no promise on the fibers of g. -/
def matchesAt (F g : Table) (n : Nat) := W n (fun x => if F x = g x then 1 else 0)

def predictTree (g : Table) (n : Nat) (r y : Bits) : Tree 1 :=
  .leaf _ (pick (IL.fiber g n y) n r)

private def ok (F : Table) (n : Nat) (y z : Bits) :=
  if z.length = n ∧ F z = y then 1 else 0

private theorem local_weight (F g : Table) (n : Nat) (y : Bits) :
    2^n * (IL.total (IL.fiber g n y) (fun x => if F x = g x then 1 else 0))^2 ≤
      2 * (IL.fiber g n y).length * W n (fun r =>
        IL.total (IL.fiber g n y) (reward (predictTree g n r) F n)) := by
  let xs := IL.fiber g n y
  let k := IL.total xs (fun x => if F x = g x then 1 else 0)
  let p := ok F n y
  have len : xs.length ≤ 2^n := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (words_length n))
  have he : (xs.map p).sum = k := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hx
    simp [p,ok,mem_words.mp h₁,of_decide_eq_true h₂]
  have h := pick_weight xs n len p
  rw [he] at h
  have hr (r : Bits) :
      p (pick xs n r) * k ≤ IL.total xs (reward (predictTree g n r) F n) := by
    unfold k IL.total
    rw [← Diagonal.mul_sum]
    apply sum_map_mono
    intro x hx
    have hxg := of_decide_eq_true (List.mem_filter.mp hx).2
    by_cases hxF : F x = g x
    · simp only [if_pos hxF,↓reduceIte,Nat.mul_one,reward,hxF,hxg,predictTree,run]
      exact Nat.le_refl _
    · simp only [if_neg hxF,Nat.mul_zero,Nat.zero_le]
  have hw := W_mono n (fun r _ => Nat.le_trans (Nat.le_of_eq (Nat.mul_comm k _)) (hr r))
  unfold W at hw
  rw [Diagonal.mul_sum] at hw
  rw [Nat.pow_two,← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right k h)
  rw [Nat.mul_assoc (2 * xs.length),Nat.mul_comm _ k]
  exact Nat.mul_le_mul_left _ hw

/-- A random member of the proposed fiber inverts with probability
at least half the square of the forward agreement fraction. -/
theorem prediction_bound (F g : Table) (n : Nat) :
    (matchesAt F g n)^2 ≤ 2 * W n (fun r => payoff (predictTree g n r) n F) := by
  let ys := support g n
  let L (y : Bits) := (IL.fiber g n y).length
  let S (y : Bits) := W n (fun r => IL.total (IL.fiber g n y) (reward (predictTree g n r) F n))
  have hL : (ys.map L).sum = 2^n := by
    have h := by_fiber g n (fun _ => 1)
    simpa only [W_const,IL.total,List.map_const',List.sum_replicate_nat,Nat.mul_one] using h.symm
  have he : W n (fun r => payoff (predictTree g n r) n F) = (ys.map S).sum := by
    unfold S W
    rw [sum_map_comm ys (words n) (fun y r =>
      IL.total (IL.fiber g n y) (reward (predictTree g n r) F n))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    exact by_fiber g n (reward (predictTree g n r) F n)
  rw [matchesAt,by_fiber g,he]
  exact weighted_bound ys _ L S (2^n) (Nat.pow_pos (by decide)) (Nat.le_of_eq hL)
    (fun y _ => local_weight F g n y)

end OWF.Oracle
