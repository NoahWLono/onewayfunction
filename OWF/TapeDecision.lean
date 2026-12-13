import OWF.TapeEquiv
import OWF.Separation
import OWF.Scalar

namespace OWF.TM

/-- A decision machine accepts by writing the single bit 1. -/
def InP (L : Bits → Prop) : Prop :=
  ∃ D : Bits → Bits, Computes D ∧ ∀ x, D x = [true] ↔ L x

/-- Polynomially bounded certificates, checked by a deterministic polynomial
    time machine on the self-delimiting pair of input and certificate. -/
def InNP (L : Bits → Prop) : Prop :=
  ∃ V : Bits → Bits, Computes V ∧ ∃ k : Nat,
    ∀ x, L x ↔ ∃ w : Bits, w.length ≤ (x.length+2)^k ∧ V (joinB x w) = [true]

/-- Total parsing specifies the language even on malformed encodings. -/
def parseQuery (x : Bits) : Query :=
  (fstB x, fstB (sndB x), sndB (sndB x))

def encoded (L : Query → Prop) (x : Bits) : Prop := L (parseQuery x)

private theorem parse_length (x : Bits) : (parseQuery x).1.length ≤ x.length := by
  simp only [parseQuery, fstB, List.length_take, List.length_drop]
  omega

private theorem poly_parse : Poly parseQuery :=
  poly_fstB.pair ((poly_fstB.comp poly_sndB).pair (poly_sndB.comp poly_sndB))

private def checkWitness (V : Query × Bits → Bool) (p : Bits) : Bits :=
  let q := parseQuery (fstB p)
  let w := sndB p
  if decide (w.length = q.1.length) && V (q,w) then [true] else [false]

private theorem poly_checkWitness {V : Query × Bits → Bool} (hV : Poly V) :
    Poly (checkWitness V) := by
  have hp := poly_parse.comp poly_fstB
  have hw : Poly (fun p => decide ((sndB p).length = (parseQuery (fstB p)).1.length)) :=
    (UPoly.len poly_sndB).eq (UPoly.len (Poly.fst.comp hp))
  exact Poly.branch (hw.conj (hV.comp (hp.pair poly_sndB)))
    (Poly.const [true]) (Poly.const [false])

private theorem checkWitness_iff (V : Query × Bits → Bool) (x w : Bits) :
    checkWitness V (joinB x w) = [true] ↔
      w.length = (parseQuery x).1.length ∧ V (parseQuery x, w) = true := by
  simp [checkWitness]

/-- Only linear length witnesses are needed for this translated language.
    The verifier enforces exact witness length inside that upper bound. -/
theorem encodeNP {L : Query → Prop} (h : OWF.InNP L) : InNP (encoded L) := by
  obtain ⟨V,hV,hL⟩ := h
  refine ⟨checkWitness V, computes_iff.mpr (poly_checkWitness hV), 1, fun x => ?_⟩
  rw [encoded, hL, Nat.pow_one]
  constructor
  · rintro ⟨w, hw, hv⟩
    have := parse_length x
    exact ⟨w, by omega, (checkWitness_iff V x w).mpr ⟨hw, hv⟩⟩
  · rintro ⟨w, _, hv⟩
    exact ⟨w, (checkWitness_iff V x w).mp hv⟩

/-- On actual encodings the parser recovers the exact query. -/
theorem decodeP {L : Query → Prop} (h : InP (encoded L)) : OWF.InP L := by
  obtain ⟨D, hD, hd⟩ := h
  let enc := fun q : Query => Univ.request q.1 q.2.1 q.2.2
  have he : Poly enc :=
    Poly.fst.joinB ((Poly.fst.comp Poly.snd).joinB (Poly.snd.comp Poly.snd))
  refine ⟨fun q => decide (D (enc q) = [true]), ?_, fun q => ?_⟩
  · exact Poly.eqB.comp (((computes_iff.mp hD).comp he).pair (Poly.const [true]))
  · rw [decide_eq_true_eq, hd]
    simp [encoded, parseQuery, enc, Univ.request]

theorem encodedP_iff {L : Query → Prop} : InP (encoded L) ↔ OWF.InP L := by
  refine ⟨decodeP, ?_⟩
  rintro ⟨D,hD,hd⟩
  refine ⟨fun x => if D (parseQuery x) then [true] else [false], ?_, ?_⟩
  · exact computes_iff.mpr
      (Poly.branch (hD.comp poly_parse) (Poly.const [true]) (Poly.const [false]))
  · intro x
    simp [encoded, ← hd]

/-- A deterministic decision procedure can simply ignore the certificate. -/
theorem InP.inNP {L : Bits → Prop} (h : InP L) : InNP L := by
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨fun p => D (fstB p), computes_iff.mpr ((computes_iff.mp hD).comp poly_fstB),
    0, fun x => ?_⟩
  constructor
  · exact fun hx => ⟨[], Nat.zero_le _, by simpa using (hd x).mpr hx⟩
  · rintro ⟨w, _, hw⟩
    exact (hd x).mp (by simpa using hw)

/-- Any one-way function separates the two tape-machine classes, witnessed
    by the decision problem for extending a proposed preimage prefix. -/
theorem machine_prefix_separation {f : Bits → Bits} (hf : OneWay f) :
    InNP (encoded (HasExtension f)) ∧ ¬ InP (encoded (HasExtension f)) :=
  ⟨encodeNP hf.prefix_separation.1, fun h => hf.prefix_separation.2 (decodeP h)⟩

theorem machine_separation (h : OWF.ExistsOWF) : ∃ L, InNP L ∧ ¬ InP L := by
  obtain ⟨f,hf⟩ := h
  exact ⟨encoded (HasExtension f), machine_prefix_separation hf⟩

theorem machine_strict (h : OWF.ExistsOWF) :
    (∀ L : Bits → Prop, InP L → InNP L) ∧ ¬ (∀ L : Bits → Prop, InNP L → InP L) := by
  obtain ⟨L,hNP,hP⟩ := machine_separation h
  exact ⟨fun _ => InP.inNP, fun he => hP (he L hNP)⟩

end OWF.TM
