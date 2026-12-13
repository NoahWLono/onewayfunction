import OWF.Basic

/-!
Counting on explicit lists. The image bound does not assume injectivity,
surjectivity, length regularity of the function, or efficient inversion.
-/

namespace OWF

/-- A list of distinct elements cannot be longer than any list covering it. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (hd : xs.Nodup) (hs : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hd'⟩ := List.nodup_cons.mp hd
    have hxy : x ∈ ys := hs List.mem_cons_self
    have hs' : xs ⊆ ys.erase x := by
      intro a ha
      have hne : a ≠ x := by
        intro h
        exact hx (h ▸ ha)
      exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons_of_mem _ ha))
    have h := ih hd' hs'
    rw [List.length_erase_of_mem hxy] at h
    have := List.length_pos_of_mem hxy
    rw [List.length_cons]
    omega

/-- On a uniform m-bit challenge, verification of any proposed n-bit
preimage can succeed at most 2^n times out of 2^m. -/
theorem range_bound (n m : Nat) (f a : Bits → Bits) :
    ((words m).filter (fun y => decide ((a y).length = n ∧ f (a y) = y))).length ≤ 2 ^ n := by
  have he : ((words n).map f).length = 2 ^ n := by rw [List.length_map, words_length]
  refine Nat.le_trans ?_ (Nat.le_of_eq he)
  apply nodup_length_le_of_subset ((words_nodup m).sublist List.filter_sublist)
  intro y hy
  obtain ⟨hlen, hval⟩ := of_decide_eq_true (List.mem_filter.mp hy).2
  exact List.mem_map.mpr ⟨a y, mem_words.mpr hlen, hval⟩

theorem sum_map_le_length_mul {α : Type} (l : List α) (f : α → Nat) (b : Nat)
    (h : ∀ a ∈ l, f a ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem exists_maximizer {α : Type} (l : List α) (f : α → Nat) (h : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases hl : l = []
    · subst l
      exact ⟨a, by simp⟩
    obtain ⟨x,hx,hm⟩ := ih hl
    rcases Nat.le_total (f a) (f x) with ha | ha
    · refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ha
      · exact hm y hy
    · refine ⟨a, List.mem_cons_self, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · exact Nat.le_trans (hm y hy) ha

/-- At a fixed parameter, a tape exists whose score is at least the mean.
The chosen tape may vary nonuniformly with the parameter. -/
theorem fix_tape (k : Nat) (f : Bits → Nat) :
    ∃ r : Bits, r.length = k ∧ ((words k).map f).sum ≤ 2 ^ k * f r := by
  have hp : 0 < (words k).length := by rw [words_length]; exact Nat.pow_pos (by decide)
  obtain ⟨r,hr,hm⟩ := exists_maximizer (words k) f (List.ne_nil_of_length_pos hp)
  refine ⟨r, mem_words.mp hr, ?_⟩
  have h := sum_map_le_length_mul (words k) f (f r) hm
  rw [words_length] at h
  exact h

end OWF
