import OWF.DecisionCalibration
import OWF.DecisionLearn
import OWF.DecisionSearch

namespace OWF.DecisionGame

/-- The example can be sampled efficiently from a uniform source. -/
def exampleView (f : Bits → Bits) := feature (BitGame.publicView f)
def exampleLabel := target BitGame.secret

theorem poly_exampleView {f : Bits → Bits} (hf : Poly f) : Poly (exampleView f) :=
  poly_feature (BitGame.poly_publicView hf)

theorem poly_exampleLabel : Poly exampleLabel := poly_target BitGame.poly_secret

/-- The advice index may vary arbitrarily with the length. Only the
    polynomial size bound and the evaluator are fixed in advance. -/
theorem defeats_menu {f : Bits → Bits} (hf : OneWay f)
    {A : Family} (ha : Poly A) (l d : Nat) :
    ∃ M, ∀ N : Nat, M ≤ N → ∀ i : Nat, i ≤ (N+2)^d →
      ¬competitive (exampleView f) exampleLabel N (coins l N)
        (fun y r => A (unary i,unary N,y,r)) (N^6) := by
  obtain ⟨C,hC,k,hsearch⟩ := menu_search hf.1 ha l d
  obtain ⟨K,hK⟩ := Amp.secure_half hf.2 C hC k
  obtain ⟨L,hL⟩ := exp_dominates_mul 8 5
  refine ⟨(max (max 4 L) ((max 8 K)^2))^2,fun N hN i hi hc => ?_⟩
  obtain ⟨n,hn,lo,hiN⟩ := Amp.cover 0 _ N hN
  obtain ⟨m,hm,hlo,hhi⟩ := Amp.cover 0 (max 8 K) n (Nat.le_trans (Nat.le_max_right _ _) hn)
  let b := n + coins l N
  have hb : BitGame.close (BitGame.publicView f) BitGame.secret n b
      (fun y r => predictor (atIndex A (unary i)) N (unary n,y,r)) (n^4) := by
    simp only [predictor,unary_length]
    exact calibrate (by omega) lo hiN (Nat.le_of_lt (hL n (by omega))) hc
  have hh := BitGame.hybrid f (BitGame.nextBit (predictor (atIndex A (unary i)) N) n) m b (m^2)
    (fun _ hj => BitGame.transfer_bits (by omega) hlo hhi hj hb) (IL.verifies f m)
  rw [IL.real_verifies] at hh
  exact BitGame.contradict_half (by omega) hh (hsearch m n N i hlo hhi lo hiN hi) (hK m (by omega))

theorem hard_of_oneWay {f : Bits → Bits} (hf : OneWay f) :
    Hard (exampleView f) exampleLabel 6 := by
  intro A ha l
  obtain ⟨M,hM⟩ := defeats_menu hf (ha.comp (Poly.snd (X := Bits))) l 0
  exact ⟨M,fun N hN => hM N hN 0 (Nat.zero_le _)⟩

theorem hard_iff :
    (∃ g : Bits → Bits, Poly g ∧ ∃ label : Bits → Bool, Poly label ∧
      ∃ d : Nat, Hard g label d) ↔ TM.ExistsOWF := by
  rw [TM.existence_iff]
  constructor
  · rintro ⟨_,hg,_,hl,_,hh⟩
    exact hard_implies hg hl hh
  · rintro ⟨_,hf⟩
    exact ⟨_,poly_exampleView hf.1,_,poly_exampleLabel,6,hard_of_oneWay hf⟩

/-- The remaining lower bound concerns one explicit classification
    experiment and an additive accuracy gap of N^(-6). -/
theorem universal_iff :
    Hard (exampleView Univ.universal) exampleLabel 6 ↔ TM.ExistsOWF :=
  ⟨fun hh => TM.existence_iff.mpr
    (hard_implies (poly_exampleView Univ.universal_poly) poly_exampleLabel hh),
    fun h => hard_of_oneWay (Univ.universal_iff.mpr (TM.existence_iff.mp h))⟩

end OWF.DecisionGame
