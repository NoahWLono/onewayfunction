import OWF.EffectiveChoice

namespace OWF.Effective
open Oracle

def build (E : Nat → Strategy) : Nat → Table
  | 0 => fun x => x++x
  | n+1 => put n (build E n) (chooseSlice E n (build E n))

/-- Evaluation at length n uses n+1 stages of finite searches. -/
def hard (E : Nat → Strategy) : Table := fun x => build E (x.length+1) x

theorem valid (E : Nat → Strategy) (n : Nat) : Valid E n (build E n) := by
  induction n with
  | zero => simp [Valid,weight,total,List.map_const']
  | succ n ih => exact (chosen ih).2

theorem doubles (E : Nat → Strategy) : Rel.Doubles (hard E) := by
  intro x
  rw [hard,build,put,if_pos rfl]
  exact tables_len (chosen (valid E x.length)).1 rfl

theorem fixed (E : Nat → Strategy) (n : Nat) : Agrees n (build E n) (hard E) := by
  intro x hx
  change x.length+1 ≤ n at hx
  induction hx with
  | refl => rfl
  | @step n hn ih => rw [build,put,if_neg (Nat.ne_of_lt hn),ih]

private theorem mono (E : Nat → Strategy) {n m : Nat} (h : n ≤ m) (F : Table) :
    total E n F ≤ total E m F := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total]; exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem finish (E : Nat → Strategy) (n : Nat) : total E n (hard E) = 0 := by
  let m := depth E n
  apply all_zero (xs := worlds (depth E m))
    (f := fun F => total E n (fill m (build E m) F)) (n := m)
    (worlds_pos _) _ (Nat.le_trans (Nat.mul_le_mul_left _
      (sum_map_mono _ (fun F _ => mono E (depth_ge E n) (fill m (build E m) F)))) (valid E m))
  intro F _
  have h : Agrees m (fill m (build E m) F) (hard E) := by
    intro x hx
    have he := fixed E m x hx
    simp [fill,clean,hx,he,doubles E x]
  exact stable E n (fill_doubles _ _ _) (doubles E) h

theorem satisfies (E : Nat → Strategy) (i n : Nat) (hi : i < n) :
    count (E i) n (hard E) ≤ loss n * meanBound (E i) n :=
  total_zero E (n+1) n i (hard E) (Nat.lt_succ_self _) hi (finish E _)

theorem defeats (E : Nat → Strategy) (i : Nat) : Oracle.Hard (hard E) (E i) :=
  hard_of_count (satisfies E i)

end OWF.Effective
