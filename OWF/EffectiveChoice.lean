import OWF.EffectiveHorizon
import OWF.EffectiveBudget
import OWF.EffectiveFill
import OWF.EffectiveResample

namespace OWF.Effective
open Oracle

def put (n : Nat) (P T : Table) : Table :=
  fun x => if x.length = n then T x else P x

def weight (E : Nat → Strategy) (n m : Nat) (P : Table) :=
  ((worlds m).map (fun F => total E n (fill n P F))).sum

def Valid (E : Nat → Strategy) (n : Nat) (P : Table) :=
  (n+1) * weight E n (depth E n) P ≤ n * (worlds (depth E n)).length

def chooseSlice (E : Nat → Strategy) (n : Nat) (P : Table) :=
  let m := depth E (n+1)
  pick (tables n) (fun T => weight E (n+1) m (put n P T))
    (n+2) ((n+1)*(worlds m).length)

private theorem same_fill (n : Nat) (P T F : Table) :
    fill (n+1) (put n P T) F = fill n P (put n F T) := by
  unfold fill
  apply congrArg clean
  funext x
  unfold put
  by_cases hl : x.length < n
  · simp [hl,show x.length < n+1 by omega,show x.length ≠ n by omega]
  by_cases he : x.length = n
  · simp [he]
  simp [hl,he,show ¬x.length < n+1 by omega]

private theorem raise {E : Nat → Strategy} {n : Nat} {P : Table}
    (hv : Valid E n P) {m : Nat} (hm : depth E n ≤ m) :
    (n+1) * weight E n m P ≤ n * (worlds m).length := by
  have eq : (worlds (depth E n)).length * weight E n m P =
      (worlds m).length * weight E n (depth E n) P :=
    project m _ hm _ (fun F G h =>
      stable E n (fill_doubles n P F) (fill_doubles n P G) (fill_agrees n P h))
  apply Nat.le_of_mul_le_mul_left _ (worlds_pos (depth E n))
  rw [Nat.mul_left_comm,eq,Nat.mul_left_comm (n+1)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hv) (Nat.le_of_eq (by ac_rfl))

/-- Given any valid prefix, the extra expected loss from the next
    constraint fits within the telescoping budget. -/
theorem chosen {E : Nat → Strategy} {n : Nat} {P : Table} (hv : Valid E n P) :
    chooseSlice E n P ∈ tables n ∧ Valid E (n+1) (put n P (chooseSlice E n P)) := by
  let m := depth E (n+1)
  have hm : n < m := depth_ge E (n+1)
  let p := fun T => weight E (n+1) m (put n P T)
  have avg : ((tables n).map p).sum =
      (tables n).length * ((worlds m).map (fun F => total E (n+1) (fill n P F))).sum := by
    unfold p weight
    simp only [same_fill]
    exact slice_mean m n hm (fun F => total E (n+1) (fill n P F))
  apply pick_spec (tables n) p (n+2) ((n+1)*(worlds m).length) (tables_pos n)
  rw [avg,Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  simp only [total,sum_map_add]
  exact add_cost (raise hv (depth_mono E n)) (new_cost E n m hm P)

end OWF.Effective
