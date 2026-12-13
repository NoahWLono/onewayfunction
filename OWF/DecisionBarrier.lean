import OWF.DecisionLocal
import OWF.DecisionScale
import OWF.DecisionOptimal

namespace OWF.DecisionGame

/-- Every fixed random tape can use its own decision tree. -/
def LocalGap (f : Bits → Bits) (N q : Nat) : Prop :=
  ∀ (b : Nat) (A : Bits → Bits → Bool),
    (∀ r : Bits, r.length = b → Reads q (fun y => A y r)) →
    ¬competitive (exampleView f) exampleLabel N b A (N^6)

theorem local_both : ∃ p M : Nat, 1 ≤ p ∧ ∀ N q : Nat, M ≤ N → q^p ≤ N →
    LocalGap Univ.universal N q ∧ LocalGap diff N q := by
  obtain ⟨p,M,hp,h⟩ := scales
  refine ⟨p,M,hp,fun N q hN hq => ?_⟩
  obtain ⟨m,n,i,t,hm,hmn,hnm,hn,hlo,hhi,hsize,hi,ht,hqt,hfit,he⟩ := h N q hN hq
  have hw : Window Univ.universal m (Univ.offset i t) t :=
    ⟨hfit,determined_bit hi ht he (by omega) hfit,embed_bit hi ht he⟩
  exact ⟨fun _ _ ha => local_gap hm hmn hnm hn hlo hhi hsize hw hqt ha,
    fun _ _ ha => local_gap hm hmn hnm hn hlo hhi hsize (diff_window m) (by omega) ha⟩

/-- Even an eventual polynomial query lower bound can coexist with a
    polynomial-time classifier achieving the exact optimum. -/
theorem control :
    (∃ p M : Nat, 1 ≤ p ∧ ∀ N q : Nat, M ≤ N → q^p ≤ N → LocalGap diff N q) ∧
    (∃ C : Bits → Bool, Poly C ∧ ∀ N : Nat, 16 ≤ N → ∀ L : Bits → Bool,
      score (exampleView diff) exampleLabel N L ≤ score (exampleView diff) exampleLabel N C) ∧
    (∀ d : Nat, ¬Hard (exampleView diff) exampleLabel d) := by
  obtain ⟨p,M,hp,h⟩ := local_both
  exact ⟨⟨p,M,hp,fun N q hN hq => (h N q hN hq).2⟩,diff_optimal,diff_not_hard⟩

end OWF.DecisionGame
