import OWF.Security
import OWF.Counting

namespace OWF

/-- Coordinatewise XOR, padding a short mask with false. -/
def mask : Bits → Bits → Bits
  | [], x => x
  | _ :: _, [] => []
  | a :: s, b :: x => (a ^^ b) :: mask s x

@[simp] theorem mask_length (s x : Bits) : (mask s x).length = x.length := by
  induction s generalizing x <;> cases x <;> simp [mask, *]

@[simp] theorem mask_mask (s x : Bits) : mask s (mask s x) = x := by
  induction s generalizing x <;> cases x <;> simp [mask, *, ← Bool.xor_assoc]

theorem mask_comm {s x : Bits} (h : s.length = x.length) : mask s x = mask x s := by
  induction s generalizing x with
  | nil => cases x <;> simp_all [mask]
  | cons a s ih =>
    cases x with
    | nil => simp at h
    | cons b x =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [mask, mask, Bool.xor_comm, ih h]

theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp [List.map_const', List.sum_replicate_nat]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, sum_map_add]

theorem sum_map_mono {α : Type} (xs : List α) {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem sum_map_indicator {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map (fun x => if p x then 1 else 0)).sum = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [List.filter_cons, hx, ih, Nat.add_comm]

private theorem mask_hits_le (n : Nat) (A : Attack) (r s : Bits) :
    hits (mask s) A n r ≤ ((words n).filter (wins (mask s) A n r)).length := by
  unfold hits
  rw [← List.length_map (f := mask s)]
  apply nodup_length_le_of_subset
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ ((words_nodup n).sublist List.filter_sublist)
    intro a b hab e
    exact hab (by simpa using congrArg (mask s) e)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hx,hp⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨mem_words.mpr (by simpa using mem_words.mp hx), hp⟩

private theorem mask_unique (n : Nat) (A : Attack) (r y : Bits) :
    ((words n).filter (fun s => wins (mask s) A n r y)).length ≤ 1 := by
  let z := A (unary n, y, r)
  change _ ≤ [mask z y].length
  apply nodup_length_le_of_subset ((words_nodup n).sublist List.filter_sublist)
  intro s hs
  obtain ⟨hs,hw⟩ := List.mem_filter.mp hs
  have h : z.length = n ∧ mask s z = y := of_decide_eq_true hw
  have he := mask_comm ((mem_words.mp hs).trans h.1.symm)
  have hz : mask z y = s := by rw [← h.2, he, mask_mask]
  exact List.mem_singleton.mpr hz.symm

/-- For a fixed attack and random tape independent of the mask, summing
    its successes over all masks and all plaintexts gives at most 2^n. -/
theorem mask_sum (n : Nat) (A : Attack) (r : Bits) :
    ((words n).map (fun s => hits (mask s) A n r)).sum ≤ 2 ^ n := by
  let f (s y : Bits) := if wins (mask s) A n r y then 1 else 0
  calc
    _ ≤ ((words n).map (fun s => ((words n).map (f s)).sum)).sum := by
      apply sum_map_mono
      intro s _
      unfold f
      rw [sum_map_indicator]
      exact mask_hits_le n A r s
    _ = _ := sum_map_comm (words n) (words n) f
    _ ≤ (words n).length * 1 := by
      apply sum_map_le_length_mul
      intro y _
      unfold f
      rw [sum_map_indicator (words n) (fun s => wins (mask s) A n r y)]
      exact mask_unique n A r y
    _ = 2 ^ n := by simp

/-- An involution is its own exact inverse. Therefore if it is secure
    against every polynomial-time inverter, it cannot itself be efficient. -/
theorem involution_not_oneWay {f : Bits → Bits} (h : ∀ x, f (f x) = x) : ¬ OneWay f := by
  intro hw
  let a : Attack := fun z => f z.2.1
  have ha : Poly a := hw.1.comp (Poly.fst.comp Poly.snd)
  have he (n : Nat) : hits f a n = fun _ => 2 ^ n := by
    funext r
    unfold hits
    rw [List.filter_eq_self.mpr, words_length]
    intro x hx
    simp [wins, a, h, mem_words.mp hx]
  obtain ⟨N,hN⟩ := hw.2 a ha 0 0
  have hv := hN N (Nat.le_refl _)
  unfold successes trials at hv
  rw [he, List.map_const', List.sum_replicate_nat, words_length, Nat.pow_zero, Nat.one_mul] at hv
  exact Nat.lt_irrefl _ hv

end OWF
