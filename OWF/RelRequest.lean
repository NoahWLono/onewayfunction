import OWF.RelModel

namespace OWF.Rel

/-- Padding puts this address beyond every query made by program i on a
    source word of length u.length. -/
def challenge (i : Nat) (u y : Bits) :=
  joinB (unary i) (joinB u (joinB y (unary (coins (code i).clock u.length))))

theorem challenge_long (i : Nat) (u y : Bits) :
    coins (code i).clock u.length < (challenge i u y).length ∧
      u.length ≤ (challenge i u y).length := by
  simp only [challenge,joinB_length,unary_length]
  omega

def query (i : Nat) (z : Bits) := challenge i (fstB z) (fstB (sndB z))

def extract (p : Bits × Bits) := p.2.take (fstB p.1).length

theorem query_poly (i : Nat) : Poly (query i) :=
  (Poly.const (unary i)).joinB (poly_fstB.joinB ((poly_fstB.comp poly_sndB).joinB
    ((Univ.poly_coins (code i).clock).comp poly_fstB)))

theorem extract_poly : Poly extract :=
  Poly.take.comp ((poly_fstB.comp Poly.fst).pair Poly.snd)

theorem extract_fits (F : Oracle.Table) (i : Nat) :
    ∃ k, ∀ x : Bits, (extract (x,F (query i x))).length ≤ coins k x.length := by
  refine ⟨1,fun x => ?_⟩
  simp only [extract,fstB,List.length_take,List.length_drop,coins,Nat.pow_one]
  omega

end OWF.Rel
