import OWF.DecisionRank
import OWF.Exclusion

namespace OWF.Oracle

/-- Divide the n-bit tape ranks into equal consecutive blocks, one per list
entry. The unused ranks return the empty string. -/
def pick (xs : List Bits) (n : Nat) (r : Bits) : Bits :=
  (xs[DecisionGame.rank r / (2^n / xs.length)]?).getD []

private theorem sum_append (l r : List Nat) : (l ++ r).sum = l.sum + r.sum := by
  induction l <;> simp [*, Nat.add_assoc]

/-- Every full block contributes exactly d copies of its entry's weight. -/
private theorem blocks (xs : List Bits) (d : Nat) (hd : 0 < d) (p : Bits → Nat) :
    ((List.range (xs.length*d)).map (fun j => p ((xs[j/d]?).getD []))).sum =
      d * (xs.map p).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length*d) d,
      List.range_add, List.map_append, sum_append, List.map_map]
    have first : (List.range d).map (fun j => p (((x::xs)[j/d]?).getD [])) =
        (List.range d).map (fun _ => p x) := by
      apply List.map_congr_left
      intro j hj
      rw [Nat.div_eq_of_lt (List.mem_range.mp hj)]
      rfl
    have shift (j : Nat) : (d+j)/d = j/d+1 := by
      rw [Nat.add_comm d j, Nat.add_div_right _ hd]
    rw [first, List.map_const', List.sum_replicate_nat, List.length_range]
    simp only [Function.comp_def, shift, List.getElem?_cons_succ, ih, List.map_cons,
      List.sum_cons, Nat.mul_add]

private theorem range_lower (m n : Nat) (h : m ≤ n) (f : Nat → Nat) :
    ((List.range m).map f).sum ≤ ((List.range n).map f).sum := by
  have he : List.range n = List.range m ++ (List.range (n-m)).map (m + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le h]
  rw [he, List.map_append, sum_append]
  exact Nat.le_add_right _ _

/-- On any list of at most 2^n entries, the expected nonnegative weight
of the picked element is at least half its uniform-list expectation.
The cleared inequality also holds for the empty list. -/
theorem pick_weight (xs : List Bits) (n : Nat) (h : xs.length ≤ 2^n) (p : Bits → Nat) :
    2^n * (xs.map p).sum ≤ 2 * xs.length * ((words n).map (fun r => p (pick xs n r))).sum := by
  by_cases hz : xs = []
  · simp [hz]
  have hx : 0 < xs.length := by cases xs <;> simp_all
  let d := 2^n / xs.length
  have hd : 0 < d := Nat.div_pos h hx
  have hcost : 2^n ≤ 2 * xs.length * d := by
    have hq : xs.length * d + 2^n % xs.length = 2^n := Nat.div_add_mod _ _
    have hr := Nat.mod_lt (2^n) hx
    have hm := Nat.le_mul_of_pos_right xs.length hd
    rw [Nat.mul_assoc 2]
    omega
  let f := fun j => p ((xs[j/d]?).getD [])
  have he : (words n).map (fun r => p (pick xs n r)) = (List.range (2^n)).map f := by
    rw [← DecisionGame.rank_perm, List.map_map]
    rfl
  rw [he]
  calc
    _ ≤ 2 * xs.length * d * (xs.map p).sum := Nat.mul_le_mul_right _ hcost
    _ = 2 * xs.length * ((List.range (xs.length*d)).map f).sum := by
      rw [Nat.mul_assoc (2 * xs.length), ← blocks xs d hd p]
    _ ≤ _ := Nat.mul_le_mul_left _ (range_lower _ _ (Nat.mul_div_le _ _) f)

end OWF.Oracle
