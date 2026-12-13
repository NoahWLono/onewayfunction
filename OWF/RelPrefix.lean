import OWF.RelModel
import OWF.RelBaire

namespace OWF.Rel
open Oracle

/-- Keep an assigned finite prefix of F and use G above its cutoff. -/
private def splice (F G : Table) (m : Nat) : Table :=
  fun x => if x.length < m then F x else G x

/-- A query to the fixed prefix still consumes a step. In that case the
    answer from G is ignored and the fixed answer is used instead. -/
private def intercept (F : Table) (m : Nat) {q : Nat} (t : Tree q) : Tree q :=
  match t with
  | .leaf j z => .leaf j z
  | .ask x k =>
    .ask x (fun y => intercept F m (k (if x.length < m then F x else y)))

private theorem simulate (F G : Table) (m : Nat) {q : Nat} (t : Tree q) :
    run (intercept F m t) G = run t (splice F G m) := by
  induction t with
  | leaf => rfl
  | ask x k ih =>
    rw [intercept, run, run]
    exact ih (splice F G m x)

private def redirect (F : Table) (m : Nat) (A : Strategy) : Strategy where
  exponent := A.exponent
  tapes := A.tapes
  tree n r y := intercept F m (A.tree n r y)

/-- At length n ≥ m the challenge and every candidate of the correct
    length use only G. Incorrect lengths already lose the experiment. -/
private theorem count_eq (F G : Table) (m : Nat) (A : Strategy) (n : Nat) (hn : m ≤ n) :
    count A n (splice F G m) = count (redirect F m A) n G := by
  unfold count
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  unfold payoff
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have same (z : Bits) (hz : z.length = n) : splice F G m z = G z := by
    unfold splice
    rw [if_neg (by omega)]
  simp only [reward, redirect, same x (mem_words.mp hx), simulate]
  by_cases hz : (run (A.tree n r (G x)) (splice F G m)).length = n
  · rw [same _ hz]
  · simp [hz]

/-- Simultaneous hardness against a fixed sequence of strategies can be
    achieved beyond any already specified finite part of the table. -/
theorem positive_prefix (E : Nat → Strategy) :
    Dense (fun F => ∀ i, Oracle.Hard F (E i)) := by
  intro F hF m
  obtain ⟨G,hG,h⟩ := oracle_existence (fun i => redirect F m (E i))
  refine ⟨splice F G m, ?_, ?_, ?_⟩
  · intro x
    unfold splice
    split
    · exact hF x
    · exact hG x
  · intro x hx
    exact (if_pos hx).symm
  · intro i d
    obtain ⟨N, hN⟩ := h i d
    refine ⟨max N m, fun n hn => ?_⟩
    rw [count_eq _ _ _ _ _ (by omega)]
    exact hN n (by omega)

end OWF.Rel
