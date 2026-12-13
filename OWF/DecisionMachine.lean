import OWF.DecisionBarrier
import OWF.DecisionBayes

namespace OWF.DecisionGame

theorem loses_iff (g : Bits → Bits) (label : Bits → Bool) (n b : Nat)
    (A : Bits → Bits → Bool) (D : Nat) :
    ¬competitive g label n b A D ↔
    D * played g label n b A + 2^n * 2^b < D * (score g label n (bayes g label n) * 2^b) := by
  rw [competitive_iff_bayes, Nat.not_le]

end OWF.DecisionGame

namespace OWF.TM
open DecisionGame

/-- A binary answer uses the convention that the singleton [true]
    accepts and every other output rejects. -/
def classify (a : Bits → Bits) : Test :=
  fun p => decide (a (Univ.request p.1 p.2.1 p.2.2) = [true])

theorem classify_poly {a : Bits → Bits} (ha : Computes a) : Poly (classify a) := by
  have hp : Poly (fun p : Bits × Bits × Bits => a (Univ.request p.1 p.2.1 p.2.2)) :=
    attack_iff.mp ⟨a,ha,fun _ _ _ => rfl⟩
  exact Poly.eqB.comp (hp.pair (Poly.const [true]))

theorem classify_complete {A : Test} (ha : Poly A) :
    ∃ a : Bits → Bits, Computes a ∧ classify a = A := by
  have hb : Poly (fun p => if A p then [true] else ([] : Bits)) :=
    Poly.branch ha (Poly.const [true]) (Poly.const [])
  obtain ⟨a,hc,he⟩ := attack_iff.mpr hb
  refine ⟨a,hc,?_⟩
  funext p
  unfold classify
  rw [he]
  cases p with
  | mk u p =>
    cases p with
    | mk y r => cases h : A (u,y,r) <;> simp [h]

def optimum (N : Nat) :=
  score (exampleView Univ.universal) exampleLabel N
    (bayes (exampleView Univ.universal) exampleLabel N)

def correct (a : Bits → Bits) (k N : Nat) :=
  played (exampleView Univ.universal) exampleLabel N (coins k N)
    (fun y r => classify a (unary N,y,r))

/-- The remaining lower bound uses only an explicit efficient source,
    a machine on the public data, and finite counts on binary words. -/
theorem classification_iff :
    (∀ a : Bits → Bits, Computes a → ∀ k : Nat, ∃ M, ∀ N : Nat, M ≤ N →
      N^6 * correct a k N + 2^N * 2^(coins k N) <
        N^6 * (optimum N * 2^(coins k N))) ↔ ExistsOWF := by
  rw [← DecisionGame.universal_iff]
  constructor
  · intro h A ha k
    obtain ⟨a,hc,rfl⟩ := classify_complete ha
    obtain ⟨M,hM⟩ := h a hc k
    exact ⟨M,fun N hN => (loses_iff _ _ _ _ _ _).mpr (hM N hN)⟩
  · intro h a ha k
    obtain ⟨M,hM⟩ := h _ (classify_poly ha) k
    exact ⟨M,fun N hN => (loses_iff _ _ _ _ _ _).mp (hM N hN)⟩

end OWF.TM
