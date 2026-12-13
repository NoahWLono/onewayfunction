import OWF.Oracle

namespace OWF.Effective

/-- The budget at stage n increases by exactly 1/((n+1)(n+2)).
All comparisons here are on integer numerators. -/
theorem add_cost {n a b w : Nat} (ha : (n+1)*a ≤ n*w) (hb : (n+1)*(n+2)*b ≤ w) :
    (n+2)*(a+b) ≤ (n+1)*w := by
  have he : (n+2)*n + 1 = (n+1)*(n+1) := by
    rw [Nat.succ_mul _ n,Nat.succ_mul n n,Nat.mul_succ,Nat.succ_mul]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  calc
    (n+1)*((n+2)*(a+b)) = (n+2)*((n+1)*a) + (n+1)*(n+2)*b := by
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm,← Nat.mul_assoc (n+1) (n+2) b]
    _ ≤ (n+2)*(n*w) + w := Nat.add_le_add (Nat.mul_le_mul_left _ ha) hb
    _ = (n+1)*((n+1)*w) := by
      rw [← Nat.mul_assoc,← Nat.succ_mul,Nat.succ_eq_add_one,he,Nat.mul_assoc]

/-- Select the first entry meeting the scaled cost bound. -/
def pick (ts : List Oracle.Table) (p : Oracle.Table → Nat) (k w : Nat) : Oracle.Table :=
  (ts.find? (fun T => decide (k * p T ≤ w))).getD (fun _ => [])

theorem pick_spec (ts : List Oracle.Table) (p : Oracle.Table → Nat) (k w : Nat)
    (ht : 0 < ts.length) (h : k * (ts.map p).sum ≤ ts.length * w) :
    pick ts p k w ∈ ts ∧ k * p (pick ts p k w) ≤ w := by
  unfold pick
  cases he : ts.find? (fun T => decide (k * p T ≤ w)) with
  | some T =>
    have hT := List.find?_some he
    exact ⟨List.mem_of_find?_eq_some he,of_decide_eq_true hT⟩
  | none =>
    have hbad (x) (hx : x ∈ ts) : w+1 ≤ k * p x :=
      Nat.lt_of_not_ge (fun hle => List.find?_eq_none.mp he x hx (decide_eq_true hle))
    have hsum (xs : List Oracle.Table) (hs : ∀ x ∈ xs, x ∈ ts) :
        xs.length * (w+1) ≤ k * (xs.map p).sum := by
      induction xs with
      | nil => simp
      | cons t xs ih =>
        rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.map_cons,List.sum_cons,Nat.mul_add k]
        exact Nat.add_le_add (hbad t (hs t List.mem_cons_self))
          (ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)))
    have := hsum ts (fun _ hx => hx)
    rw [Nat.mul_succ] at this
    omega

/-- A constant nonnegative integral cost whose average is strictly
less than one must vanish. -/
theorem all_zero {xs : List Oracle.Table} {f : Oracle.Table → Nat} {n b : Nat}
    (hpos : 0 < xs.length) (he : ∀ x ∈ xs, f x = b)
    (h : (n+1)*(xs.map f).sum ≤ n*xs.length) : b = 0 := by
  rw [List.map_congr_left (g := fun _ => b) he,List.map_const',List.sum_replicate_nat] at h
  by_cases hb : b = 0
  · exact hb
  · have hh := Nat.le_trans (Nat.mul_le_mul_left (n+1)
      (Nat.le_mul_of_pos_right xs.length (show 0 < b by omega))) h
    rw [Nat.succ_mul] at hh
    omega

end OWF.Effective
