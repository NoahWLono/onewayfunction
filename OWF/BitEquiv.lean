import OWF.BitReduce
import OWF.BitSearch
import OWF.BitHybrid
import OWF.BitHeader

namespace OWF.BitGame

/-- A sufficiently accurate simulator of the one hidden bit could be
    iterated, using fresh coins, to find a full preimage. -/
theorem hard_of_oneWay {f : Bits → Bits} (hf : OneWay f) :
    Hard (publicView f) secret 4 := by
  intro A ha l
  obtain ⟨C,hC,k,hk⟩ := search hf.1 ha l
  obtain ⟨K,hK⟩ := Amp.secure_half hf.2 C hC k
  refine ⟨(max 8 K)^2,fun N hN hc => ?_⟩
  obtain ⟨n,hn,hlo,hhi⟩ := Amp.cover 0 (max 8 K) N hN
  have hh := hybrid f (nextBit A N) n (coins l N) (n^2)
    (fun _ hi => transfer (by omega) hlo hhi hi hc) (IL.verifies f n)
  rw [IL.real_verifies] at hh
  exact contradict_half (by omega) hh (hk n N hlo hhi) (hK n (by omega))

theorem hard_iff :
    (∃ g : Bits → Bits, Poly g ∧ ∃ label : Bits → Bool, Poly label ∧
      ∃ d : Nat, Hard g label d) ↔ TM.ExistsOWF := by
  rw [TM.existence_iff]
  constructor
  · rintro ⟨_,hg,_,hl,_,hh⟩
    exact hard_implies hg hl hh
  · rintro ⟨_,hf⟩
    exact ⟨_,poly_publicView hf.1,_,poly_secret,4,hard_of_oneWay hf⟩

/-- An explicit pair of efficient functions, with a fixed error exponent. -/
theorem universal_iff :
    Hard (publicView Univ.universal) secret 4 ↔ TM.ExistsOWF :=
  ⟨fun hh => TM.existence_iff.mpr (hard_implies
      (poly_publicView Univ.universal_poly) poly_secret hh),
    fun h => hard_of_oneWay (Univ.universal_iff.mpr (TM.existence_iff.mp h))⟩

end OWF.BitGame
