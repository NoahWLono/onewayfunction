import OWF.MenuMachine

namespace OWF.Menu
open DecisionGame

/-- The lower bound compares finite counts for the exhaustive optimum
    and programs chosen separately at every source length. -/
def fails (c l i N : Nat) : Bool :=
  let b := coins l N
  let C := played (exampleView Univ.universal) exampleLabel N b
    (fun y r => classifier c (unary i,unary N,y,r))
  decide (N^6 * C + 2^N * 2^b < N^6 * (TM.optimum N * 2^b))

def gap (c l d N : Nat) : Bool :=
  (List.range ((N+2)^d+1)).all (fun i => fails c l i N)

theorem gap_iff (c l d N : Nat) : gap c l d N = true ↔ ∀ i, i ≤ (N+2)^d →
    ¬competitive (exampleView Univ.universal) exampleLabel N (coins l N)
      (fun y r => classifier c (unary i,unary N,y,r)) (N^6) := by
  simp only [gap,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,fails,decide_eq_true_eq,
    loses_iff,TM.optimum]

theorem criterion (d : Nat) (hd : 1 ≤ d) :
    (∀ c l : Nat, ∃ M, ∀ N : Nat, M ≤ N → gap c l d N = true) ↔ TM.ExistsOWF := by
  constructor
  · intro h
    apply DecisionGame.universal_iff.mp
    intro A ha l
    obtain ⟨i,c,he⟩ := transfer ha l
    obtain ⟨M,hM⟩ := h c l
    refine ⟨max i M,fun N hN => ?_⟩
    have hi : i ≤ (N+2)^d := Nat.le_trans (by omega) (Nat.le_pow hd)
    have hh := (gap_iff c l d N).mp (hM N (by omega)) i hi
    unfold competitive at hh ⊢
    rw [he N] at hh
    exact hh
  · intro h c l
    have hu := Univ.universal_iff.mpr (TM.existence_iff.mp h)
    obtain ⟨M,hM⟩ := defeats_menu hu (classifier_poly c) l d
    exact ⟨M,fun N hN => (gap_iff _ _ _ _).mpr (hM N hN)⟩

end OWF.Menu
