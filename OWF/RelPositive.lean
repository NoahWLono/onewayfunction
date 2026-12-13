import OWF.EffectiveOracle
import OWF.OracleAdvice
import OWF.RelEquiv
import OWF.RelTree
import OWF.RelPlant

namespace OWF.Rel
open Oracle

/-- Simulate a query to the modified table with a single query to the
    hidden table. At nonreserved addresses the reply from T is discarded.
    The original table F is fixed before T is selected. -/
private def route (F : Table) (m : Nat) {q : Nat} (t : Tree q) : Tree q :=
  match t with
  | .leaf j z => .leaf j z
  | .ask w k => .ask (sndB w) (fun answer =>
      route F m (k (if reserved m w then padded w answer else F w)))

private theorem run_route (F T : Table) (m : Nat) {q : Nat} (t : Tree q) :
    run (route F m t) T = run t (plant F m T) := by
  induction t with
  | leaf => rfl
  | ask w k ih =>
    rw [route, run, run]
    exact ih (plant F m T w)

private def routed (F : Table) (m : Nat) (a : Strategy) : Strategy where
  exponent := a.exponent
  tapes := a.tapes
  tree n r y := route F m (a.tree n r y)

/-- The target to invert is T itself. The machine receives its oracle
    answers from the modified table, as simulated by the routed tree. -/
private theorem routed_count (F : Table) (m : Nat) (P : Code) (k n : Nat)
    {T : Table} (hT : Doubles T) :
    count (routed F m (strategy P k)) n T =
      anySuccesses T (fun p => eval P (plant F m T) (Univ.request p.1 p.2.1 p.2.2)) k n := by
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
  have hy : (T x).length = n+n := by rw [hT, hl]
  have he (z : Bits) : (z.length = n ∧ T z = T x) ↔ T z = T x := by
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    have hz := hT z
    rw [h, hy] at hz
    omega
  simp only [reward, routed, run_route, strategy_run P k n (plant F m T) (T x) r hy
    (mem_words.mp hr), he, anyWins, decide_eq_true_eq]

/-- At even indices handle relative oracle attacks, at odd indices run
    exhaustive inversion and tests for approximation with advice. -/
private def tests (F : Table) (m : Nat) : Nat → Strategy :=
  fun i => if i%2 = 0 then
    routed F m (strategy (code (unpack (i/2)).1) (unpack (i/2)).2)
  else if i%4 = 1 then exhaust (candidate (i/4))
  else advised (eval (code (i/4)) F)

def hidden (F : Table) (m : Nat) := Effective.hard (tests F m)
def positive (F : Table) (m : Nat) := plant F m (hidden F m)

theorem hidden_doubles (F : Table) (m : Nat) : Doubles (hidden F m) :=
  Effective.doubles _

theorem hidden_not_poly (F : Table) (m : Nat) : ¬ Poly (hidden F m) := by
  apply exhaustive_exclusion
  intro i
  have h : Oracle.Hard (hidden F m) (tests F m (4*i+1)) := Effective.defeats _ _
  simpa only [tests,show (4*i+1)%2 ≠ 0 by omega,if_false,show (4*i+1)%4=1 by omega,
    if_true,show (4*i+1)/4 = i by omega] using h

/-- Uniform in arbitrary advice strings, which may change every length.
The predictor may use the entire base oracle. -/
theorem hidden_agreement (F : Table) (m : Nat) {g : Table} (hg : Efficient F g) :
    ∃ N, ∀ n : Nat, N ≤ n → ∀ a : Bits, a.length ≤ n →
      (matchesAt (hidden F m) (fun x => g (joinB a x)) n)^2 ≤
        12 * loss n * (a.length+1)^2 * 2^(a.length+n) := by
  obtain ⟨P,hP,rfl⟩ := hg
  obtain ⟨i,rfl⟩ := complete hP
  refine ⟨4*i+4,fun n hn a ha => advice_bound _ _ a n ha ?_⟩
  have e : tests F m (4*i+3) = advised (eval (code i) F) := by
    simp only [tests, show (4*i+3)%2 ≠ 0 by omega, if_false, show (4*i+3)%4 ≠ 1 by omega,
      show (4*i+3)/4 = i by omega]
  rw [← e]
  exact Effective.satisfies _ _ _ hn

theorem positive_not_poly (F : Table) (m : Nat) : ¬ Poly (positive F m) :=
  fun hp => hidden_not_poly F m (efficient_poly hp (plant_efficient F m (hidden_doubles F m)))

theorem hidden_secure (F : Table) (m : Nat) : Secure (positive F m) (hidden F m) := by
  let T := hidden F m
  have hT := hidden_doubles F m
  intro A hA k d
  obtain ⟨a,⟨P,hP,he⟩,ha⟩ := hA
  obtain ⟨i,hi⟩ := complete hP
  have hard : Oracle.Hard T (routed F m (strategy P k)) := by
    let j := pack i k
    have hh : Oracle.Hard T (tests F m (2*j)) := Effective.defeats _ _
    simpa only [tests,show (2*j)%2 = 0 by omega,if_true,show (2*j)/2 = j by omega,
      j,unpack_pack,hi] using hh
  have eq : (fun p : Bits × Bits × Bits =>
      eval P (plant F m T) (Univ.request p.1 p.2.1 p.2.2)) = A := by
    funext p
    change eval P (positive F m) _ = A p
    rw [he]
    exact ha _ _ _
  obtain ⟨N,hN⟩ := hard d
  refine ⟨N,fun n hn => ?_⟩
  rw [← eq, ← routed_count F m P k n hT]
  exact hN n hn

theorem planted_hard (F : Table) (m : Nat) :
    ∃ T : Table, Doubles T ∧ Secure (plant F m T) T :=
  ⟨hidden F m,hidden_doubles F m,hidden_secure F m⟩

theorem positive_exists (F : Table) (m : Nat) : ExistsOWF (positive F m) :=
  ⟨_,plant_efficient F m (hidden_doubles F m),hidden_secure F m⟩

theorem positive_sparse (F : Table) (hF : Doubles F) (m : Nat) :
    ∃ G : Table, Doubles G ∧ Sparse m F G ∧ ExistsOWF G := by
  obtain ⟨T,hT,hs⟩ := planted_hard F m
  exact ⟨plant F m T, plant_doubles hF m T, plant_sparse F m T,
    T, plant_efficient F m hT, hs⟩

end OWF.Rel
