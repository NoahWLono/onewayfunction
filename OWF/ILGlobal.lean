import OWF.ILBase

namespace OWF.IL

/-!
Sum a conditional estimate over fibers of an arbitrary function. A fiber
that violates a local error bound is charged to the sum of the errors on
that fiber. Neither regularity of the fibers nor injectivity is required.
-/

private theorem partition (xs : List Bits) (p : Bits → Bool) (g : Bits → Nat) :
    total xs g = total (xs.filter p) g + total (xs.filter (fun x => !(p x))) g := by
  unfold total
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> omega

private theorem by_parts (f : Bits → Bits) (g h : Bits → Nat) (ys xs : List Bits)
    (hc : ∀ x ∈ xs, f x ∈ ys)
    (he : ∀ y : Bits, let zs := xs.filter (fun x => decide (f x = y))
                      0 < zs.length → total zs g ≤ total zs h) :
    total xs g ≤ total xs h := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons x _ => exact absurd (hc x List.mem_cons_self) (by simp)
  | cons a ys ih =>
    let p := fun x => decide (f x = a)
    let zs := xs.filter (fun x => !(p x))
    have hc' : ∀ x ∈ zs, f x ∈ ys := by
      intro x hx
      obtain ⟨hx, hp⟩ := List.mem_filter.mp hx
      exact (List.mem_cons.mp (hc x hx)).resolve_left (by simpa [p] using hp)
    have right : total zs g ≤ total zs h := by
      apply ih zs hc'
      intro y ws hw
      have hy : y ≠ a := by
        obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hw
        obtain ⟨hx, hx'⟩ := List.mem_filter.mp hx
        have hne : f x ≠ a := by simpa [p] using (List.mem_filter.mp hx).2
        rwa [← of_decide_eq_true hx']
      have hw' : ws = xs.filter (fun x => decide (f x = y)) := by
        unfold ws zs
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases hx : f x = y <;> simp [p, hx, hy]
      rw [hw'] at hw ⊢
      exact he y hw
    have left : total (xs.filter p) g ≤ total (xs.filter p) h := by
      by_cases hp : 0 < (xs.filter p).length
      · exact he a hp
      · have hnil := List.length_eq_zero_iff.mp (show (xs.filter p).length = 0 by omega)
        simp [hnil, total]
    rw [partition xs p g, partition xs p h]
    exact Nat.add_le_add left right

private theorem scale {α : Type} (xs : List α) (g : α → Nat) (c : Nat) :
    (xs.map (fun x => c * g x)).sum = c * (xs.map g).sum := by
  induction xs <;> simp [*, Nat.mul_add]

private theorem single_le {α : Type} (xs : List α) (g : α → Nat) (a : α) (ha : a ∈ xs) :
    g a ≤ (xs.map g).sum := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · omega
    · have := ih ht
      omega

private def errors (L : Nat) (E : Nat → Bits → Nat) (x : Bits) :=
  ((List.range L).map (fun j => E j x)).sum

private theorem sum_errors {n D L R : Nat} {E : Nat → Bits → Nat}
    (hD : 4 ≤ D) (he : ∀ j, j < L → D^3 * L * W n (E j) ≤ 2^n * R) :
    D^2 * W n (errors L E) ≤ R * 2^n := by
  by_cases hl : L = 0
  · have h0 : errors 0 E = fun _ => 0 := by funext x; simp [errors]
    simp [hl, h0, W_const]
  have hs := sum_map_le_length_mul (List.range L) (fun j => D^3 * L * W n (E j))
    (2^n * R) (fun j hj => he j (List.mem_range.mp hj))
  rw [List.length_range, scale] at hs
  unfold W errors
  rw [sum_map_comm (words n) (List.range L) (fun x j => E j x)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hl)
  rw [← Nat.mul_assoc, Nat.mul_comm L (D^2), Nat.mul_comm R]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega : 0 < D) (by decide : 2 ≤ 3)))) hs

private theorem local_error {xs : List Bits} {D L R T H C : Nat} {E : Nat → Bits → Nat}
    (ht : H ≤ T)
    (hg : (∀ j, j < L → D * total xs (E j) ≤ xs.length * R) →
      (D-2) * xs.length * H ≤ (D*C + xs.length) * T) :
    R * (D-2) * (xs.length * H) ≤
      T * (R * (D*C + xs.length) + D^2 * total xs (errors L E)) := by
  by_cases ok : ∀ j, j < L → D * total xs (E j) ≤ xs.length * R
  · calc
      _ = R * ((D-2) * xs.length * H) := by ac_rfl
      _ ≤ R * ((D*C + xs.length) * T) := Nat.mul_le_mul_left _ (hg ok)
      _ = T * (R * (D*C + xs.length)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp ok
    have hjl : j < L := by
      apply Nat.lt_of_not_ge
      intro hj'
      exact hj (fun h => False.elim (Nat.not_lt_of_ge hj' h))
    have hjb : xs.length * R ≤ D * total xs (E j) := by
      exact Nat.le_of_not_ge (fun h => hj (fun _ => h))
    have hsum : total xs (E j) ≤ total xs (errors L E) := by
      apply sum_map_mono
      intro x _
      exact single_le (List.range L) (fun i => E i x) j (List.mem_range.mpr hjl)
    calc
      _ = H * ((D-2) * (xs.length * R)) := by ac_rfl
      _ ≤ T * (D * (D * total xs (errors L E))) :=
        Nat.mul_le_mul ht (Nat.mul_le_mul (by omega)
          (Nat.le_trans hjb (Nat.mul_le_mul_left _ hsum)))
      _ = T * (D^2 * total xs (errors L E)) := by rw [Nat.pow_two, Nat.mul_assoc D]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

private theorem total_const (xs : List Bits) (c : Nat) :
    total xs (fun _ => c) = xs.length * c := by
  simp [total, List.map_const', List.sum_replicate_nat]

private theorem total_congr (xs : List Bits) {g h : Bits → Nat}
    (he : ∀ x ∈ xs, g x = h x) : total xs g = total xs h :=
  congrArg List.sum (List.map_congr_left he)

private theorem evaluate (xs : List Bits) (D R T : Nat) (g h : Bits → Nat) :
    total xs (fun x => T * (R * (D * g x + 1) + D^2 * h x)) =
      T * (R * (D * total xs g + xs.length) + D^2 * total xs h) := by
  unfold total
  rw [scale, sum_map_add, scale, sum_map_add, scale, scale]
  simp [List.map_const', List.sum_replicate_nat]

/-- Convert conditional sampling bounds on good fibers to an unconditional
    bound. The two additive units pay for the good-fiber slack and for all
    exceptional fibers, respectively. -/
theorem global_bound {f : Bits → Bits} {n k D L R : Nat} {E : Nat → Bits → Nat}
    {A : Attack} {P : Bits → Bits → Bool}
    (hD : 4 ≤ D) (hR : 0 < R)
    (he : ∀ j, j < L → D^3 * L * W n (E j) ≤ 2^n * R)
    (hg : ∀ y : Bits, let xs := fiber f n y
      0 < xs.length → (∀ j, j < L → D * total xs (E j) ≤ xs.length * R) →
        (D-2)*xs.length * hits (coins k n) (fun r => A (unary n,y,r)) (P y) ≤
          (D*count xs (P y) + xs.length) * 2^(coins k n)) :
    (D-2) * W n (fun x => hits (coins k n) (fun r => A (unary n,f x,r)) (P (f x))) ≤
      (D * W n (fun x => if P (f x) x then 1 else 0) + 2*2^n) * 2^(coins k n) := by
  let T := 2^(coins k n)
  let H := fun y => hits (coins k n) (fun r => A (unary n,y,r)) (P y)
  let I := fun x => if P (f x) x then 1 else 0
  let G := fun x => R * (D-2) * H (f x)
  let B := fun x => T * (R * (D * I x + 1) + D^2 * errors L E x)
  have part : total (words n) G ≤ total (words n) B := by
    apply by_parts f G B ((words n).map f) (words n)
      (fun x hx => List.mem_map.mpr ⟨x,hx,rfl⟩)
    intro y xs hx
    have eqy (x : Bits) (hx : x ∈ xs) : f x = y := of_decide_eq_true (List.mem_filter.mp hx).2
    have left : total xs G = R * (D-2) * (xs.length * H y) := by
      rw [total_congr xs (h := fun _ => R * (D-2) * H y)
        (g := G) (by intro x h; unfold G; rw [eqy x h]), total_const]
      ac_rfl
    have ic : total xs I = count xs (P y) := by
      rw [total_congr xs (h := fun x => if P y x then 1 else 0)
        (g := I) (by intro x h; unfold I; rw [eqy x h])]
      exact sum_map_indicator xs (P y)
    have ht : H y ≤ T := by
      unfold H hits count T
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (words_length _))
    unfold B
    rw [left, evaluate, ic]
    exact local_error ht (hg y hx)
  unfold B at part
  rw [evaluate, words_length] at part
  have hg' : total (words n) G = R * ((D-2) * W n (fun x => H (f x))) := by
    unfold total G W
    rw [scale, Nat.mul_assoc]
  rw [hg'] at part
  apply Nat.le_of_mul_le_mul_left _ hR
  apply Nat.le_trans part
  have hs := sum_errors hD he
  change T * (R * (D * W n I + 2^n) + D^2 * W n (errors L E)) ≤
    R * ((D * W n I + 2*2^n) * T)
  calc
    _ ≤ T * (R * (D * W n I + 2^n) + R * 2^n) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hs _)
    _ = _ := by rw [← Nat.mul_add, Nat.add_assoc, ← Nat.two_mul]; ac_rfl

end OWF.IL
