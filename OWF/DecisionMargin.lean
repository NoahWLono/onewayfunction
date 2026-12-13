import OWF.DecisionRank

namespace OWF.DecisionGame

/-!
## Recovering a probability from threshold classifications

For a fiber of size s containing u positives, use two integer cutoffs
bracketing the ideal threshold u·2^n/s. Disagreements outside this interval
carry enough regret to pay for the corresponding error in the vote count.
-/

private def cut (t : Nat) (x : Bits) (_ : Bits) : Nat :=
  if rank x < t then 1 else 0

private def yes (A : Bits → Bits → Bool) (x r : Bits) : Nat :=
  if A x r then 1 else 0

private def integral (n b : Nat) (F : Bits → Bits → Nat) : Nat :=
  W n (fun x => W b (F x))

private theorem scale_sum (xs : List Bits) (a : Nat) (f : Bits → Nat) :
    (xs.map (fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs <;> simp [*, Nat.mul_add]

private theorem integrate {n b c d : Nat} {F G H : Bits → Bits → Nat}
    (h : ∀ x : Bits, x.length = n → ∀ r : Bits, c * F x r ≤ c * G x r + d * H x r) :
    c * integral n b F ≤ c * integral n b G + d * integral n b H := by
  simp only [integral,W,← scale_sum,← sum_map_add]
  apply sum_map_mono
  intro x hx
  exact sum_map_mono _ (fun r _ => h x (mem_words.mp hx) r)

private theorem cut_count (n b t : Nat) : integral n b (cut t) = min t (2^n) * 2^b := by
  have hh : W n (fun z => if rank z < t then 1 else 0) = min t (2^n) := by
    by_cases h : t < 2^n
    · have ht := List.mem_range.mpr h
      rw [← rank_perm] at ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      rw [Nat.min_eq_left (Nat.le_of_lt h)]
      exact rank_count n z (mem_words.mp hz)
    · rw [Nat.min_eq_right (by omega)]
      have he : W n (fun z => if rank z < t then 1 else 0) = W n (fun _ => 1) := by
        unfold W
        apply congrArg List.sum
        apply List.map_congr_left
        intro x hx
        have hr := rank_lt x
        rw [mem_words.mp hx] at hr
        exact if_pos (by omega)
      rw [he, W_const, Nat.mul_one]
  rw [← hh, Nat.mul_comm _ (2^b)]
  unfold integral cut
  simp only [W_const]
  simp only [W,scale_sum]

private theorem yes_count (n b : Nat) (A : Bits → Bits → Bool) :
    integral n b (yes A) = IL.count (words (n+b)) (fun r => A (r.take n) (r.drop n)) := by
  rw [IL.count, ← sum_map_indicator]
  change _ = W (n+b) _
  rw [W_split]
  unfold integral yes W
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have hx' := mem_words.mp hx
  rw [← hx']
  simp only [List.take_left,List.drop_left]

private theorem low_cut {a D s u : Nat} (hu : u ≤ s) (hd : 1 ≤ D)
    (ha : 8*D ≤ a) (hs : 0 < s) :
    ∃ t : Nat, t ≤ a ∧ D * (u*a) ≤ D * (s*t) + s*a ∧
      ∀ j : Nat, j < t → s*a ≤ 4*D * (u*a-j*s) := by
  let c := 4*D*s
  let x := 4*D*(u*a) - s*a
  let t := x / c
  have hc : 0 < c := Nat.mul_pos (by omega) hs
  have hc' : c ≤ s*a := by
    unfold c
    rw [Nat.mul_comm (4*D)]
    exact Nat.mul_le_mul_left _ (by omega)
  have lo : c*t ≤ x := Nat.mul_div_le x c
  have hi : x < c*t + c := by
    have h := Nat.div_add_mod x c
    have h' := Nat.mod_lt x hc
    unfold t
    omega
  refine ⟨t,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hc
    apply Nat.le_trans lo
    unfold x c
    rw [Nat.mul_assoc (4*D) s a]
    exact Nat.le_trans (Nat.sub_le _ _)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu))
  · have he : c*t = 4*(D*(s*t)) := by unfold c; ac_rfl
    unfold x at hi
    rw [Nat.mul_assoc 4 D, he] at hi
    omega
  · intro j hj
    have hj' := Nat.le_trans (Nat.mul_le_mul_left c (Nat.le_of_lt hj)) lo
    have hx : c ≤ x := Nat.le_trans
      (by simpa using Nat.mul_le_mul_left c (show 1 ≤ t by omega)) lo
    unfold x at hj' hx
    have he : c*j = 4*D*(j*s) := by unfold c; ac_rfl
    rw [he] at hj'
    rw [Nat.mul_sub]
    omega

private theorem high_cut {a D s u : Nat} (hd : 1 ≤ D)
    (ha : 8*D ≤ a) (hs : 0 < s) :
    ∃ t : Nat, D * (s * min t a) ≤ D * (u*a) + s*a ∧
      ∀ j : Nat, t ≤ j → s*a ≤ 4*D * (j*s-u*a) := by
  let c := 4*D*s
  let x := 4*D*(u*a) + s*a
  let t := x / c + 1
  have hc : 0 < c := Nat.mul_pos (by omega) hs
  have hc' : c ≤ s*a := by
    unfold c
    rw [Nat.mul_comm (4*D)]
    exact Nat.mul_le_mul_left _ (by omega)
  have lo : c*t ≤ x + c := by
    unfold t
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le x c) _
  have hi : x < c*t := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self _)
  refine ⟨t,?_,?_⟩
  · apply Nat.le_trans (Nat.mul_le_mul_left D
      (Nat.mul_le_mul_left s (Nat.min_le_left t a)))
    have he : c*t = 4*(D*(s*t)) := by unfold c; ac_rfl
    unfold x at lo
    rw [Nat.mul_assoc 4 D, he] at lo
    omega
  · intro j hj
    have hj' := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left c hj)
    unfold x at hj'
    have he : c*j = 4*D*(j*s) := by unfold c; ac_rfl
    rw [he] at hj'
    rw [Nat.mul_sub]
    omega

private theorem absolute_margin {a b D s u C G L H : Nat}
    (hl : D*(u*a) ≤ D*(s*L) + s*a)
    (hh : D*(s*H) ≤ D*(u*a) + s*a)
    (hmin : s*a*(L*b) ≤ s*a*C + 4*D*G)
    (hmax : s*a*C ≤ s*a*(H*b) + 4*D*G) :
    D*((u*(a*b)-s*C) + (s*C-u*(a*b)))*a ≤ s*(a*b)*a + 4*D^2*G := by
  rcases Nat.le_total (s*C) (u*(a*b)) with h|h
  · have hl' : D*(u*(a*b))*a ≤ D*(s*C)*a + (s*(a*b)*a + 4*D^2*G) := by
      calc
        _ = D*(u*a)*(b*a) := by ac_rfl
        _ ≤ (D*(s*L) + s*a)*(b*a) := Nat.mul_le_mul_right _ hl
        _ = D*(s*a*(L*b)) + s*(a*b)*a := by rw [Nat.add_mul]; ac_rfl
        _ ≤ D*(s*a*C + 4*D*G) + s*(a*b)*a :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hmin) _
        _ = _ := by rw [Nat.mul_add,Nat.pow_two]; ac_rfl
    rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.mul_sub,Nat.sub_mul]
    omega
  · have hh' : D*(s*C)*a ≤ D*(u*(a*b))*a + (s*(a*b)*a + 4*D^2*G) := by
      calc
        _ = D*(s*a*C) := by ac_rfl
        _ ≤ D*(s*a*(H*b) + 4*D*G) := Nat.mul_le_mul_left _ hmax
        _ = D*(s*H)*(b*a) + 4*D^2*G := by rw [Nat.mul_add,Nat.pow_two]; ac_rfl
        _ ≤ (D*(u*a) + s*a)*(b*a) + 4*D^2*G :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) _
        _ = _ := by rw [Nat.add_mul]; ac_rfl
    rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.mul_sub,Nat.sub_mul]
    omega

/-- Classification regret controls the absolute error in the fraction of
positive answers, with a discretization allowance of 1/D. -/
theorem margin (n b D s u : Nat) (A : Bits → Bits → Bool) (hu : u ≤ s)
    (hd : 1 ≤ D) (ht : 8*D ≤ 2^n) :
    D * ((u*2^(n+b) - s*IL.count (words (n+b)) (fun r => A (r.take n) (r.drop n))) +
      (s*IL.count (words (n+b)) (fun r => A (r.take n) (r.drop n)) - u*2^(n+b))) * 2^n ≤
      s * 2^(n+b) * 2^n + 4*D^2 * W n (fun t => W b (fun r =>
        wrong s u (2^n) (rank t) (A t r))) := by
  by_cases hz : s = 0
  · have hu' : u = 0 := by omega
    simp [hz,hu']
  have hs : 0 < s := by omega
  obtain ⟨L,hL,hl,hl'⟩ := low_cut hu hd ht hs
  obtain ⟨H,hh,hh'⟩ := high_cut (u := u) hd ht hs
  let G := fun t r => wrong s u (2^n) (rank t) (A t r)
  have hlo : s*2^n * integral n b (cut L) ≤
      s*2^n * integral n b (yes A) + 4*D * integral n b G := by
    apply integrate
    intro t _ r
    simp only [cut,yes,G,wrong]
    by_cases hj : rank t < L
    · cases ha : A t r <;> simp [hj,ha]
      exact hl' _ hj
    · simp [hj]
  have hhi : s*2^n * integral n b (yes A) ≤
      s*2^n * integral n b (cut H) + 4*D * integral n b G := by
    apply integrate
    intro t _ r
    simp only [cut,yes,G,wrong]
    by_cases hj : rank t < H
    · cases ha : A t r <;> simp [hj,ha]
    · cases ha : A t r <;> simp [hj,ha]
      exact hh' _ (by omega)
  rw [cut_count, Nat.min_eq_left hL, yes_count] at hlo
  rw [cut_count, yes_count] at hhi
  rw [Nat.pow_add]
  exact absolute_margin hl hh hlo hhi

end OWF.DecisionGame
