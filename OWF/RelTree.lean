import OWF.RelModel
import OWF.RelLength

namespace OWF.Rel
open Oracle

/-- Unroll a state machine as an adaptive query tree. The first counter
bounds tree depth and the second counts actual steps remaining. A leaf
may retain unused depth. -/
private def unroll (P : Code) (x : Bits) : (q : Nat) → Nat → Bits → Tree q
  | 0, _, s => .leaf 0 s
  | q+1, 0, s => .leaf (q+1) s
  | q+1, t+1, s => .ask (ask P x s) (fun a => unroll P x q t (move P x s a))

private theorem run_unroll (P : Code) (F : Table) (x : Bits) (q t : Nat) (s : Bits)
    (h : t ≤ q) : run (unroll P x q t s) F = loop P F x s t := by
  induction q generalizing t s with
  | zero =>
    have ht : t = 0 := by omega
    subst t
    rfl
  | succ q ih =>
    cases t with
    | zero => rfl
    | succ t =>
      rw [unroll, run, loop]
      exact ih t _ (by omega)

/-- The tree is fixed before choosing the oracle. Its query budget
accommodates the input header, challenge and random tape. -/
def strategy (P : Code) (k : Nat) : Strategy where
  exponent := Rel.exponent P.clock k
  tapes := coins k
  tree n r y :=
    let x := Univ.request (unary n) y r
    unroll P x ((n+2)^(Rel.exponent P.clock k)) (coins P.clock x.length) []

theorem strategy_run (P : Code) (k n : Nat) (F : Table) (y r : Bits)
    (hy : y.length = n+n) (hr : r.length = coins k n) :
    run ((strategy P k).tree n r y) F = eval P F (Univ.request (unary n) y r) :=
  run_unroll P F _ _ _ [] (fit P.clock k n y r hy hr)

/-- A doubling oracle makes the length check in the tree game redundant.
Consequently all correct preimages are counted in both experiments. -/
theorem strategy_count (P : Code) (k n : Nat) {F : Table} (hF : Doubles F) :
    count (strategy P k) n F =
      anySuccesses F (fun p => eval P F (Univ.request p.1 p.2.1 p.2.2)) k n := by
  unfold count anySuccesses
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  unfold payoff anyHits
  rw [← sum_map_indicator]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have hl := mem_words.mp hx
  have hy : (F x).length = n+n := by rw [hF,hl]
  have he (z : Bits) : (z.length = n ∧ F z = F x) ↔ F z = F x := by
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    have hz := hF z
    rw [h, hy] at hz
    omega
  simp only [reward, strategy_run P k n F (F x) r hy (mem_words.mp hr), he,
    anyWins, decide_eq_true_eq]

theorem strategy_hard (P : Code) (k : Nat) {F : Table} (hF : Doubles F)
    (hh : Oracle.Hard F (strategy P k)) (d : Nat) :
    ∃ N, ∀ n : Nat, N ≤ n →
      n^d * anySuccesses F (fun p => eval P F (Univ.request p.1 p.2.1 p.2.2)) k n <
        trials k n := by
  obtain ⟨N,hN⟩ := hh d
  refine ⟨N,fun n hn => ?_⟩
  rw [← strategy_count P k n hF]
  exact hN n hn

end OWF.Rel
