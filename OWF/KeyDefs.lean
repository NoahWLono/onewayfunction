import OWF.Scalar

namespace OWF.Keys

abbrev KeyAttack := Bits × Bits × Bits × Bits → Bits

def applyKey (B : KeyAttack) (a : Bits) : Attack := fun q => B (a,q)

def row (F : Bits × Bits → Bits) (a x : Bits) := F (a,x)

/-- Use the first floor(sqrt n) bits as secret input. Parse a public key
    from the remaining bits, then give both key and image to the attacker. -/
def packed (F : Bits × Bits → Bits) (z : Bits) :=
  let m := Amp.base 0 z.length
  let a := fstB (z.drop m)
  joinB a (F (a,z.take m))

theorem packed_eq (F : Bits × Bits → Bits) (a x p : Bits) (m n : Nat)
    (hx : x.length = m) (hz : (x ++ joinB a p).length = n)
    (hlo : m^2 ≤ n) (hhi : n < (m+1)^2) :
    packed F (x ++ joinB a p) = joinB a (row F a x) := by
  simp only [packed,hz,Amp.base_eq 0 m n hlo hhi,← hx,List.drop_left,List.take_left,
    fstB_joinB,row]

theorem poly_packed {F : Bits × Bits → Bits} (hf : Poly F) : Poly (packed F) := by
  have ht := Poly.take.comp (Poly.pair (Amp.poly_base 0) Poly.ident)
  have ha := poly_fstB.comp (Poly.drop.comp (Poly.pair (Amp.poly_base 0) Poly.ident))
  simpa only [unary_length] using ha.joinB (hf.comp (ha.pair ht))

/-- At each sufficiently large length, one public key can be chosen
    after fixing the attack and its polynomial tape budget. -/
def HardKeys (F : Bits × Bits → Bits) (c w : Nat) : Prop :=
  ∀ B : KeyAttack, Poly B → ∀ l : Nat, ∃ M : Nat, ∀ m : Nat, M ≤ m →
    ∃ a : Bits, 2^a.length ≤ m^c ∧
      trials l m ≤ m^w * W m (Amp.failures (row F a) (applyKey B a) l m)

end OWF.Keys
