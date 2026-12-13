import OWF.OracleBound
import OWF.Compact
import OWF.Simultaneous
import OWF.Enumeration

namespace OWF.Oracle

/-- The experiment for a single challenge and tree inspects a finite part
    of the oracle, without any advance restriction on queried lengths. -/
def Stable {α : Type} (F : Table) (p : Table → α) : Prop :=
  ∃ m, ∀ G, Agrees m F G → p F = p G

theorem stable_run (F : Table) {q : Nat} (t : Tree q) :
    Stable F (run t) := by
  induction t with
  | leaf => exact ⟨0, fun _ _ => rfl⟩
  | ask z k ih =>
    obtain ⟨m,hm⟩ := ih (F z)
    refine ⟨max m (z.length+1), fun G h => ?_⟩
    rw [run, run, ← h z (by omega)]
    exact hm G (fun x hx => h x (by omega))

theorem stable_reward (F : Table) {q : Nat} (A : Bits → Tree q) (n : Nat) (x : Bits) :
    Stable F (fun G => reward A G n x) := by
  obtain ⟨m,hm⟩ := stable_run F (A (F x))
  let z := run (A (F x)) F
  refine ⟨max m (x.length+z.length+1), fun G h => ?_⟩
  have hr := hm G (fun w hw => h w (by omega))
  have hz := h z (by omega)
  unfold reward
  simp only [← h x (by omega), ← hr]
  unfold z at hz
  rw [← hz]

theorem stable_sum {α : Type} (F : Table) (xs : List α) (p : Table → α → Nat)
    (h : ∀ x, Stable F (fun G => p G x)) :
    Stable F (fun G => (xs.map (p G)).sum) := by
  induction xs with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨l,hl⟩ := h x
    refine ⟨max j l, fun G hg => ?_⟩
    simp only [List.map_cons, List.sum_cons, hj G (fun y hy => hg y (by omega)),
      hl G (fun y hy => hg y (by omega))]

theorem stable_count (F : Table) (a : Strategy) (n : Nat) : Stable F (count a n) :=
  stable_sum F (words (a.tapes n)) (fun G r => payoff (a.tree n r) n G) (fun r =>
    stable_sum F (words n) (fun G => reward (a.tree n r) G n) (stable_reward F (a.tree n r) n))

theorem count_bound (a : Strategy) (m n : Nat) (hn : n < m) :
    ((worlds m).map (count a n)).sum ≤ (worlds m).length * meanBound a n := by
  unfold count meanBound
  rw [sum_map_comm (worlds m) (words (a.tapes n)) (fun F r => payoff (a.tree n r) n F),
    Nat.mul_left_comm, ← words_length (a.tapes n)]
  exact sum_map_le_length_mul _ _ _ (fun r _ =>
    resampling_bound (a.tree n r) n (worlds m) (worlds_resample m n hn))

/-- Simultaneously satisfy every constraint below a finite cutoff. -/
theorem finite_good (E : Nat → Strategy) (m : Nat) :
    ∃ F ∈ worlds m, ∀ n, n < m → ∀ i, i < n →
      count (E i) n F ≤ loss n * meanBound (E i) n := by
  apply across_lengths (worlds m) (worlds_pos m) m (fun n i => count (E i) n)
    (fun n i => meanBound (E i) n)
  · intro n i
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
  · exact fun n hn i _ => count_bound (E i) m n hn

/-- No fixed oracle-free description of F is supplied. Trees may query
    arbitrary other lengths and choose their next query from the full answer. -/
theorem common_oracle (E : Nat → Strategy) :
    ∃ F : Table, (∀ x, (F x).length = x.length + x.length) ∧
      ∀ i n, i < n → count (E i) n F ≤ loss n * meanBound (E i) n := by
  let S := fun m => Classical.choose (finite_good E m)
  have hs := fun m => Classical.choose_spec (finite_good E m)
  obtain ⟨F,hF,hc⟩ := compact S (fun m x hx => worlds_len (hs m).1 hx)
  refine ⟨F,hF,fun i n hi => ?_⟩
  obtain ⟨l,hl⟩ := stable_count F (E i) n
  obtain ⟨j,hj,hg⟩ := hc l (n+1)
  rw [hl (S j) hg]
  exact (hs j).2 n hj i hi

theorem oracle_existence (E : Nat → Strategy) :
    ∃ F : Table, (∀ x, (F x).length = x.length + x.length) ∧ ∀ i, Hard F (E i) := by
  obtain ⟨F,hF,h⟩ := common_oracle E
  exact ⟨F,hF,fun i => hard_of_count (h i)⟩

def noQueries (A : Attack) (k : Nat) : Strategy where
  exponent := 0
  tapes := coins k
  tree n r y := .leaf _ (A (unary n,y,r))

theorem noQueries_eq (A : Attack) (k n : Nat) (F : Table) :
    count (noQueries A k) n F = successes F A k n := by
  unfold count successes
  congr 1
  apply List.map_congr_left
  intro r _
  unfold hits payoff
  rw [← sum_map_indicator]
  simp only [reward, noQueries, run, wins, decide_eq_true_eq]
  rfl

theorem oracle_and_secure (E : Nat → Strategy) :
    ∃ F : Table, (∀ x, (F x).length = x.length + x.length) ∧
      Secure F ∧ ∀ i, Hard F (E i) := by
  let both (j : Nat) := if j%2 = 0 then E (j/2)
    else noQueries (attackPairAt (j/2)).1 (attackPairAt (j/2)).2
  obtain ⟨F,hl,h⟩ := oracle_existence both
  refine ⟨F,hl,?_,fun i => ?_⟩
  · intro A ha k d
    obtain ⟨i,hi⟩ := attackPairAt_complete A ha k
    have he : both (2*i+1) = noQueries A k := by
      simp only [both, show (2*i+1)%2 ≠ 0 by omega, if_false, show (2*i+1)/2 = i by omega, hi]
    have hm := h (2*i+1)
    rw [he] at hm
    simpa only [noQueries_eq] using hm d
  · simpa [both, show (2*i)%2 = 0 by omega, show (2*i)/2 = i by omega] using h (2*i)

end OWF.Oracle
