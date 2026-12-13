import OWF.ULocal

namespace OWF.Univ

/-- A successful attack is covered by the menu if at least one menu
    member succeeds on the very same input and random tape. -/
def Covered (f : Bits → Bits) (A : Attack) (k n : Nat) (menu : List Attack) : Prop :=
  ∀ x r : Bits, x.length = n → r.length = coins k n → wins f A n r (f x) = true →
    ∃ B ∈ menu, wins f B n r (f x) = true

private theorem union_bound {α β : Type} (xs : List α) (ys : List β)
    (p : α → Bool) (q : β → α → Bool)
    (h : ∀ x ∈ xs, p x = true → ∃ y ∈ ys, q y x = true) :
    (xs.filter p).length ≤ (ys.map (fun y => (xs.filter (q y)).length)).sum := by
  let s := fun x y => if q y x then 1 else 0
  rw [← sum_map_indicator]
  calc
    _ ≤ (xs.map (fun x => (ys.map (s x)).sum)).sum := by
      apply sum_map_mono
      intro x hx
      split
      next hp =>
        obtain ⟨y, hy, he⟩ := h x hx hp
        have hp' : 0 < (ys.filter (fun z => q z x)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hy, he⟩)
        unfold s
        rw [sum_map_indicator]
        exact hp'
      next => exact Nat.zero_le _
    _ = _ := by
      rw [sum_map_comm xs ys s]
      simp only [s, sum_map_indicator]

theorem Covered.sum_bound {f : Bits → Bits} {A : Attack} {k n : Nat}
    {menu : List Attack} (h : Covered f A k n menu) :
    successes f A k n ≤ (menu.map (fun B => successes f B k n)).sum := by
  unfold successes
  rw [sum_map_comm menu _ (fun B => hits f B n)]
  apply sum_map_mono
  intro r hr
  exact union_bound (words n) menu (fun x => wins f A n r (f x))
    (fun B x => wins f B n r (f x))
    (fun x hx => h x r (mem_words.mp hx) (mem_words.mp hr))

/-- The choice among polynomially many local attacks may see the entire
    challenge. Only the individual menu members have a locality restriction. -/
theorem local_menu :
    ∃ p : Nat, 1 ≤ p ∧ ∀ d e : Nat, ∃ N, ∀ n : Nat, N ≤ n →
      ∀ (A : Attack) (k q : Nat) (menu : List Attack), q^p ≤ n → menu.length ≤ n^e →
        (∀ B ∈ menu, Local.LocalAt B k n q) → Covered universal A k n menu →
        n^d * successes universal A k n < trials k n := by
  obtain ⟨p, hp, hlocal⟩ := universal_local
  refine ⟨p, hp, fun d e => ?_⟩
  obtain ⟨N, hN⟩ := hlocal (d+e)
  refine ⟨N, fun n hn A k q menu hq hlen hmem hcov => ?_⟩
  have hs := hcov.sum_bound
  by_cases hempty : menu = []
  · rw [hempty, List.map_nil, List.sum_nil] at hs
    rw [Nat.eq_zero_of_le_zero hs, Nat.mul_zero]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨B, hB, hmax⟩ := exists_maximizer menu (fun C => successes universal C k n) hempty
  calc
    _ ≤ n^d * (menu.length * successes universal B k n) :=
      Nat.mul_le_mul_left _ (Nat.le_trans hs (sum_map_le_length_mul _ _ _ hmax))
    _ ≤ n^d * (n^e * successes universal B k n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlen)
    _ = n^(d+e) * successes universal B k n := by rw [Nat.pow_add, Nat.mul_assoc]
    _ < trials k n := hN n hn B k q hq (hmem B hB)

/-- No attack that always picks its successful answers from a fixed list
    of at most n+1 strings achieves non-negligible inversion probability. -/
theorem short_list (d : Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → ∀ (A : Attack) (k : Nat) (xs : List Bits), xs.length ≤ n+1 →
      (∀ x r : Bits, x.length = n → r.length = coins k n →
        wins universal A n r (universal x) = true → A (unary n, universal x, r) ∈ xs) →
      n^d * successes universal A k n < trials k n := by
  obtain ⟨p, hp, hmenu⟩ := local_menu
  obtain ⟨N, hN⟩ := hmenu d 2
  refine ⟨max N 2, fun n hn A k xs hlen hxs => ?_⟩
  let guess : Bits → Attack := fun z _ => z
  apply hN n (by omega) A k 0 (xs.map guess)
  · rw [Nat.zero_pow (by omega)]
    exact Nat.zero_le _
  · rw [List.length_map, Nat.pow_two]
    have := Nat.mul_le_mul_left n (show 2 ≤ n by omega)
    omega
  · intro B hB
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hB
    intro _ _ i
    exact .leaf 0 (bit z i)
  · intro x r hx hr hw
    let z := A (unary n, universal x, r)
    exact ⟨guess z, List.mem_map.mpr ⟨z, hxs x r hx hr hw, rfl⟩, hw⟩

end OWF.Univ
