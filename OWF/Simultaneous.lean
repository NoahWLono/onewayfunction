import OWF.Mask

namespace OWF

private theorem common_multiple {β : Type} (os : List β) (b : β → Nat)
    (hb : ∀ o, 0 < b o) : ∃ D : Nat, 0 < D ∧ ∀ o ∈ os, b o ∣ D := by
  induction os with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons o os ih =>
    obtain ⟨d, hd, h⟩ := ih
    refine ⟨b o * d, Nat.mul_pos (hb o) hd, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (h a hmem) _

private theorem scale_sum {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs <;> simp [*, Nat.mul_add]

private theorem member_le_sum {β : Type} (os : List β) (f : β → Nat)
    {o : β} (ho : o ∈ os) : f o ≤ (os.map f).sum := by
  induction os with
  | nil => contradiction
  | cons a os ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ho with rfl | hmem
    · omega
    · have := ih hmem
      omega

private theorem below_mean {α : Type} (xs : List α) (hx : 0 < xs.length)
    (f : α → Nat) (B : Nat) (h : (xs.map f).sum ≤ xs.length * B) :
    ∃ x ∈ xs, f x ≤ B := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x ∈ xs, B + 1 ≤ f x := fun x hx' =>
    Nat.lt_of_not_ge (fun hle => hno ⟨x, hx', hle⟩)
  have hm := Nat.le_trans (sum_map_mono xs (f := fun _ => B + 1) (g := f) hall) h
  rw [List.map_const', List.sum_replicate_nat, Nat.mul_succ] at hm
  omega

/-- If each score averages at most its own positive bound, a single sample
meets all bounds with a common factor equal to the number of scores.
A positive common multiple clears denominators before averaging. -/
theorem simultaneous {α β : Type} (xs : List α) (hx : 0 < xs.length) (os : List β)
    (score : β → α → Nat) (bound : β → Nat) (hb : ∀ o, 0 < bound o)
    (h : ∀ o, (xs.map (score o)).sum ≤ xs.length * bound o) :
    ∃ x ∈ xs, ∀ o ∈ os, score o x ≤ os.length * bound o := by
  obtain ⟨D, hD, hd⟩ := common_multiple os bound hb
  let weight (o : β) := D / bound o
  let total (x : α) := (os.map (fun o => weight o * score o x)).sum
  have norm (o : β) (ho : o ∈ os) : weight o * bound o = D :=
    Nat.div_mul_cancel (hd o ho)
  have hs : (xs.map total).sum ≤ xs.length * (os.length * D) := by
    unfold total
    rw [sum_map_comm xs os (fun x o => weight o * score o x),
        Nat.mul_left_comm xs.length os.length]
    apply sum_map_le_length_mul
    intro o ho
    rw [scale_sum xs (score o)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (h o))
    rw [Nat.mul_left_comm, norm o ho]
    exact Nat.le_refl _
  obtain ⟨x, hmem, htotal⟩ := below_mean xs hx total _ hs
  refine ⟨x, hmem, ?_⟩
  intro o ho
  have hw : 0 < weight o := Nat.div_pos (Nat.le_of_dvd hD (hd o ho)) (hb o)
  apply Nat.le_of_mul_le_mul_left _ hw
  rw [Nat.mul_left_comm (weight o) os.length, norm o ho]
  exact Nat.le_trans (member_le_sum os (fun a => weight a * score a x) ho) htotal


private theorem sum_range_succ (m : Nat) (f : Nat → Nat) :
    ((List.range (m+1)).map f).sum = ((List.range m).map f).sum + f m := by
  rw [List.range_succ, List.map_append, List.map_singleton]
  generalize (List.range m).map f = l
  induction l <;> simp [*, Nat.add_assoc]

/-- Sum the bounds 1 / ((n+1)(n+2)) for n < m, clearing denominators.
The sum telescopes to m / (m+1), strictly below one. -/
private theorem telescoping_bound (m N : Nat) (b : Nat → Nat)
    (h : ∀ n, n < m → (n+1) * (n+2) * b n ≤ N) :
    (m+1) * ((List.range m).map b).sum ≤ m * N := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (fun n hn => h n (by omega))
    have last := h m (Nat.lt_succ_self m)
    rw [sum_range_succ]
    let s := ((List.range m).map b).sum
    apply Nat.le_of_mul_le_mul_left (c := m+1) _ (Nat.succ_pos _)
    calc
      (m+1) * ((m+2) * (s + b m)) =
          (m+2) * ((m+1) * s) + (m+1) * (m+2) * b m := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (m+1) (m+2) s, Nat.mul_assoc]
      _ ≤ (m+2) * (m * N) + N := Nat.add_le_add (Nat.mul_le_mul_left _ prev) last
      _ = (m+1) * ((m+1) * N) := by
        rw [← Nat.mul_assoc, ← Nat.succ_mul, ← Nat.mul_assoc]
        congr 1
        simp only [Nat.succ_mul, Nat.mul_succ]
        omega

private theorem across_avoid {α : Type} (xs : List α) (hx : 0 < xs.length)
    (m : Nat) (cost : Nat → α → Nat)
    (h : ∀ n, n < m → (n+1) * (n+2) * (xs.map (cost n)).sum ≤ xs.length) :
    ∃ x ∈ xs, ∀ n, n < m → cost n x = 0 := by
  let total (x : α) := ((List.range m).map (fun n => cost n x)).sum
  have hlt : (xs.map total).sum < xs.length := by
    unfold total
    rw [sum_map_comm xs (List.range m) (fun x n => cost n x)]
    apply Nat.lt_of_mul_lt_mul_left (a := m + 1)
    exact Nat.lt_of_le_of_lt (telescoping_bound m _ (fun n => (xs.map (cost n)).sum) h)
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) hx)
  have hex : ∃ x ∈ xs, total x = 0 := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ x ∈ xs, 1 ≤ total x := fun x hx' =>
      Nat.pos_of_ne_zero (fun e => hno ⟨x, hx', e⟩)
    have hm := sum_map_mono xs (f := fun _ => 1) (g := total) hall
    rw [List.map_const', List.sum_replicate_nat, Nat.mul_one] at hm
    exact Nat.not_le_of_lt hlt hm
  obtain ⟨x, hx', he⟩ := hex
  refine ⟨x, hx', fun n hn => Nat.eq_zero_of_le_zero ?_⟩
  rw [← he]
  exact member_le_sum (List.range m) (fun n => cost n x) (List.mem_range.mpr hn)

/-- One sample simultaneously controls every score at every length below m.
There are n scores at length n. The multiplicative loss is polynomial in n,
independent of the horizon m. -/
theorem across_lengths {α : Type} (xs : List α) (hx : 0 < xs.length) (m : Nat)
    (score : Nat → Nat → α → Nat) (bound : Nat → Nat → Nat)
    (hb : ∀ n i, 0 < bound n i)
    (h : ∀ n, n < m → ∀ i, i < n →
      (xs.map (score n i)).sum ≤ xs.length * bound n i) :
    ∃ x ∈ xs, ∀ n, n < m → ∀ i, i < n →
      score n i x ≤ n * (n+1) * (n+2) * bound n i := by
  let mult (n : Nat) := n * (n+1) * (n+2)
  let bad (n i : Nat) (x : α) := if mult n * bound n i < score n i x then 1 else 0
  let cost (n : Nat) (x : α) := ((List.range n).map (fun i => bad n i x)).sum
  have hbad (n : Nat) (hn : n < m) (i : Nat) (hi : i < n) :
      mult n * (xs.map (bad n i)).sum ≤ xs.length := by
    apply Nat.le_of_mul_le_mul_right _ (hb n i)
    rw [Nat.mul_right_comm, ← scale_sum]
    refine Nat.le_trans (sum_map_mono xs ?_) (h n hn i hi)
    intro x _
    unfold bad
    split
    · rw [Nat.mul_one]
      omega
    · simp
  have hcost (n : Nat) (hn : n < m) :
      (n+1) * (n+2) * (xs.map (cost n)).sum ≤ xs.length := by
    by_cases hz : n = 0
    · simp [hz, cost, List.map_const']
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    unfold cost
    rw [sum_map_comm xs (List.range n) (fun x i => bad n i x), ← scale_sum]
    simpa only [List.length_range] using sum_map_le_length_mul (List.range n)
      (fun i => mult n * (xs.map (bad n i)).sum) xs.length
      (fun i hi => hbad n hn i (List.mem_range.mp hi))
  obtain ⟨x, hx', he⟩ := across_avoid xs hx m cost hcost
  refine ⟨x, hx', ?_⟩
  intro n hn i hi
  have hp : bad n i x ≤ cost n x :=
    member_le_sum (List.range n) (fun i => bad n i x) (List.mem_range.mpr hi)
  rw [he n hn] at hp
  exact Nat.le_of_not_gt (fun hgt => by simp [bad, mult, hgt] at hp)

end OWF
