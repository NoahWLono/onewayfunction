import OWF.BitGame

namespace OWF.BitGame

/-- A bit beyond the end of a string has the value false. -/
theorem poly_bit : Poly (fun p : Bits × Bits => bit p.1 p.2.length) := by
  have h : Poly (fun p : Bits × Bits => decide ((p.1.drop p.2.length).take 1 = [true])) :=
    Poly.eqB.comp ((Poly.take.comp ((Poly.const [true]).pair
      (Poly.drop.comp (Poly.snd.pair Poly.fst)))).pair (Poly.const [true]))
  have he (x : Bits) (i : Nat) : decide ((x.drop i).take 1 = [true]) = bit x i := by
    rw [List.take_one,List.head?_drop,bit]
    cases x[i]? with
    | none => rfl
    | some b => cases b <;> rfl
  simpa only [he] using h

theorem poly_secret : Poly secret := by
  have hn : Poly (fun z : Bits => unary (Amp.base 0 z.length)) := Amp.poly_base 0
  have ha := poly_fstB.comp (Poly.drop.comp (hn.pair Poly.ident))
  have hi := Keys.poly_index.comp (hn.pair ha)
  simpa only [unary_length] using poly_bit.comp (Poly.ident.pair hi)

theorem poly_publicView {f : Bits → Bits} (hf : Poly f) : Poly (publicView f) := by
  apply Keys.poly_packed
  have hi := Keys.poly_index.comp (Poly.snd.pair Poly.fst)
  have ht := Poly.take.comp (Poly.pair hi Poly.snd)
  simpa only [unary_length] using (hf.comp Poly.snd).joinB ht

theorem poly_nextBit {A : Test} (ha : Poly A) :
    Poly (fun p : Bits × Bits × Bits => nextBit A p.1.length p.2.1 p.2.2) := by
  have hy : Poly (fun p : Bits × Bits × Bits => p.2.1) := Poly.fst.comp Poly.snd
  have hj := (codeAt_poly.comp (poly_sndB.comp hy)).joinB hy
  exact ha.comp ((Poly.size.comp Poly.fst).pair (hj.pair (Poly.snd.comp Poly.snd)))

end OWF.BitGame
