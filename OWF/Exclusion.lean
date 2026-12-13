import OWF.Oracle

namespace OWF.Oracle

/-- Ignore the oracle and invert a fixed candidate by exhaustive search. -/
def brute (g : Bits → Bits) (n : Nat) (y : Bits) :=
  ((words n).find? (fun z => decide (g z = y))).getD []

theorem brute_correct (g : Bits → Bits) (x : Bits) (n : Nat) (hx : x.length = n) :
    (brute g n (g x)).length = n ∧ g (brute g n (g x)) = g x := by
  unfold brute
  cases h : (words n).find? (fun z => decide (g z = g x)) with
  | none => exact False.elim (List.find?_eq_none.mp h x (mem_words.mpr hx) (by simp))
  | some z =>
    have hz := List.find?_some h
    exact ⟨mem_words.mp (List.mem_of_find?_eq_some h), of_decide_eq_true hz⟩

def exhaust (g : Bits → Bits) : Strategy where
  exponent := 0
  tapes _ := 0
  tree n _ y := .leaf _ (brute g n y)

theorem exhaust_perfect (g : Bits → Bits) (n : Nat) :
    count (exhaust g) n g = 2^n := by
  have he : (words n).map (reward (exhaust g |>.tree n []) g n) =
      (words n).map (fun _ => 1) := by
    apply List.map_congr_left
    intro x hx
    simp only [reward, exhaust, run, if_pos (brute_correct g x n (mem_words.mp hx))]
  unfold count
  change ((words 0).map (fun r => payoff ((exhaust g).tree n r) n g)).sum = 2^n
  rw [words, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero,
    payoff, he, List.map_const', List.sum_replicate_nat, words_length, Nat.mul_one]

theorem exhaust_breaks (g : Bits → Bits) : ¬ Hard g (exhaust g) := by
  intro h
  obtain ⟨N,hN⟩ := h 0
  have hw := hN N (Nat.le_refl _)
  rw [exhaust_perfect] at hw
  simp [exhaust] at hw

def candidate (i : Nat) (x : Bits) := attackAt i (x, [], [])

theorem covers_poly {g : Bits → Bits} (hg : Poly g) : ∃ i, candidate i = g := by
  obtain ⟨i,hi⟩ := attackAt_complete (fun p => g p.1) (hg.comp Poly.fst)
  exact ⟨i,by funext x; simp [candidate,hi]⟩

theorem exhaustive_exclusion {F : Table} (h : ∀ i, Hard F (exhaust (candidate i))) :
    ¬ Poly F := by
  intro hp
  obtain ⟨i,hi⟩ := covers_poly hp
  exact exhaust_breaks F (hi ▸ h i : Hard F (exhaust F))

/-- The high-probability strategy argument may exclude *all* efficient
    functions. This is an explicit obstruction to a uniformity inference. -/
theorem oracle_boundary (E : Nat → Strategy) :
    ∃ F : Table, (∀ x, (F x).length = x.length + x.length) ∧
      Secure F ∧ (∀ i, Hard F (E i)) ∧ ¬ Poly F := by
  let both (j : Nat) := if j%2 = 0 then E (j/2) else exhaust (candidate (j/2))
  obtain ⟨F,hl,hs,h⟩ := oracle_and_secure both
  refine ⟨F,hl,hs,fun i => ?_,exhaustive_exclusion (fun i => ?_)⟩
  · simpa [both, show (2*i)%2 = 0 by omega, show (2*i)/2 = i by omega] using h (2*i)
  · simpa only [both, show (2*i+1)%2 ≠ 0 by omega, if_false, show (2*i+1)/2 = i by omega]
      using h (2*i+1)

end OWF.Oracle
