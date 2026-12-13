import OWF.Oracle

namespace OWF.Effective
open Oracle

def bad (E : Nat → Strategy) (n i : Nat) (F : Table) :=
  if loss n * meanBound (E i) n < count (E i) n F then 1 else 0

def cost (E : Nat → Strategy) (n : Nat) (F : Table) :=
  ((List.range n).map (fun i => bad E n i F)).sum

def total (E : Nat → Strategy) : Nat → Table → Nat
  | 0, _ => 0
  | n+1, F => total E n F + cost E n F

/-- A union bound over the first n strategies. The number of violating
pairs per table averages at most 1/((n+1)(n+2)), with all denominators cleared. -/
theorem cost_bound (E : Nat → Strategy) (n : Nat) (fs : List Table)
    (h : ∀ i, i < n →
      (fs.map (count (E i) n)).sum ≤ fs.length * meanBound (E i) n) :
    (n+1)*(n+2)*(fs.map (cost E n)).sum ≤ fs.length := by
  have hbad (i : Nat) (hi : i < n) :
      loss n * (fs.map (bad E n i)).sum ≤ fs.length := by
    have hb : 0 < meanBound (E i) n :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
    apply Nat.le_of_mul_le_mul_right _ hb
    rw [Nat.mul_right_comm, ← Diagonal.mul_sum]
    refine Nat.le_trans (sum_map_mono fs ?_) (h i hi)
    intro F _
    unfold bad
    split
    · rw [Nat.mul_one]
      omega
    · simp
  by_cases hz : n = 0
  · unfold cost
    simp [hz, List.map_const']
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  unfold cost
  rw [sum_map_comm fs (List.range n) (fun F i => bad E n i F), ← Diagonal.mul_sum]
  simpa only [List.length_range] using sum_map_le_length_mul (List.range n)
    (fun i => loss n * (fs.map (bad E n i)).sum) fs.length
    (fun i hi => hbad i (List.mem_range.mp hi))

/-- A zero cumulative cost certifies every earlier test. -/
theorem total_zero (E : Nat → Strategy) (n t i : Nat) (F : Table)
    (ht : t < n) (hi : i < t) (hz : total E n F = 0) :
    count (E i) t F ≤ loss t * meanBound (E i) t := by
  have hcost : cost E t F = 0 := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [total] at hz
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
      · exact ih hlt (by omega)
      · omega
  have hbad : bad E t i F ≤ cost E t F :=
    Diagonal.term_le (List.mem_range.mpr hi) (fun j => bad E t j F)
  rw [hcost] at hbad
  exact Nat.le_of_not_gt (fun he => by simp [bad, he] at hbad)

end OWF.Effective
