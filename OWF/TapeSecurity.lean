import OWF.TapeDecision
import OWF.CoinPrefix
import OWF.Bands

/-!
A uniform fair-tape experiment. Both the public algorithm and each attacker
are single finite machine programs. The output test allows any preimage.
-/

namespace OWF.TM

def EfficientAttack (A : Attack) : Prop :=
  ∃ a : Bits → Bits, Computes a ∧ ∀ u y r, a (Univ.request u y r) = A (u,y,r)

def Secure (f : Bits → Bits) : Prop :=
  ∀ A : Attack, EfficientAttack A → ∀ k d : Nat, ∃ N, ∀ n : Nat, N ≤ n →
    n^d * anySuccesses f A k n < trials k n

def OneWay (f : Bits → Bits) : Prop := Computes f ∧ Secure f

def ExistsOWF : Prop := ∃ f, OneWay f

theorem attack_iff {A : Attack} : EfficientAttack A ↔ Poly A := by
  constructor
  · rintro ⟨a,ha,he⟩
    let req : Bits × Bits × Bits → Bits := fun p => Univ.request p.1 p.2.1 p.2.2
    have hp : Poly req :=
      Poly.fst.joinB ((Poly.fst.comp Poly.snd).joinB (Poly.snd.comp Poly.snd))
    have g : (fun p => a (req p)) = A := funext (fun p => he _ _ _)
    rw [← g]
    exact (to_poly ha).comp hp
  · exact fun h => ⟨_,of_poly (Univ.poly_decode h),Univ.decode_request A⟩

theorem secure_iff (f : Bits → Bits) : Secure f ↔ AnySecure f := by
  simp only [Secure,attack_iff,AnySecure]

theorem oneWay_iff (f : Bits → Bits) : OneWay f ↔ AnyOneWay f :=
  and_congr computes_iff (secure_iff f)

theorem variable_iff {f : Bits → Bits} (hf : Computes f) :
    VariableSecure f ↔ Secure f :=
  (variableSecure_iff (to_poly hf)).trans (secure_iff f).symm

theorem tag_iff (f : Bits → Bits) : OneWay (Tag f) ↔ OWF.OneWay f :=
  (oneWay_iff _).trans (anyOneWay_tag_iff f)

theorem existence_iff : ExistsOWF ↔ OWF.ExistsOWF :=
  (exists_congr oneWay_iff).trans existsAnyOWF_iff

/-- One specific public function, allowing arbitrary answer lengths. -/
theorem universal_iff : OneWay (Tag Univ.universal) ↔ ExistsOWF :=
  (tag_iff _).trans (Univ.universal_iff.trans existence_iff.symm)

theorem universal_computes : Computes (Tag Univ.universal) :=
  of_poly ((tag_poly_iff _).mpr Univ.universal_poly)

theorem separation (h : ExistsOWF) :
    InNP (encoded (HasExtension Univ.universal)) ∧
    ¬InP (encoded (HasExtension Univ.universal)) :=
  machine_prefix_separation (Univ.universal_iff.mpr (existence_iff.mp h))

theorem divergence_iff :
    (∀ b : Nat, ∃ N, ∀ n : Nat, N ≤ n → b < Univ.threshold n) ↔ ExistsOWF :=
  Univ.divergence_iff.trans existence_iff.symm

theorem band_peaks_iff :
    (∀ b : Nat, ∃ M : Nat, ∀ m : Nat, M ≤ m →
      ∃ t : Nat, m ≤ t ∧ t ≤ m^2 ∧ b < Univ.threshold t) ↔ ExistsOWF :=
  (Univ.band_peaks_iff 2 (by decide)).trans existence_iff.symm

/-- Absence of one-way functions would give simultaneous inversion to
    each fixed inverse-polynomial error, on arbitrarily late entire bands. -/
theorem common_bands_iff :
    (∀ q d : Nat, 1 ≤ q → 1 ≤ d →
      ∀ fs : List (Bits → Bits), (∀ f ∈ fs, Computes f) →
      ∃ (B : (Bits → Bits) → Attack) (l : (Bits → Bits) → Nat),
        (∀ f ∈ fs, EfficientAttack (B f)) ∧
        ∀ M : Nat, ∃ m : Nat, M ≤ m ∧
          ∀ t : Nat, m ≤ t → t ≤ m^q → ∀ f ∈ fs,
            t^d * (trials (l f) t - successes f (B f) (l f) t) < trials (l f) t)
    ↔ ¬ExistsOWF := by
  simp only [computes_iff,attack_iff,existence_iff]
  exact Univ.common_bands_iff

end OWF.TM
