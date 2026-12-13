import OWF.RelPure
import OWF.RelQuery

namespace OWF.Rel

theorem efficient_iff {F : Oracle.Table} (hF : Poly F) {f : Bits → Bits} :
    Efficient F f ↔ Poly f :=
  ⟨efficient_poly hF, include_poly F⟩

theorem attacks_iff {F : Oracle.Table} (hF : Poly F) {A : Attack} :
    Attacks F A ↔ Poly A := by
  rw [← TM.attack_iff]
  simp only [Attacks, TM.EfficientAttack, efficient_iff hF, TM.computes_iff]

theorem secure_iff {F : Oracle.Table} (hF : Poly F) {f : Bits → Bits} :
    Secure F f ↔ TM.Secure f := by
  simp only [Secure, TM.Secure, attacks_iff hF, TM.attack_iff]

/-- A polynomial-time oracle changes neither the eligible forward maps
    nor the eligible attackers in the ordinary tape-machine experiment. -/
theorem existence_iff {F : Oracle.Table} (hF : Poly F) : ExistsOWF F ↔ TM.ExistsOWF := by
  simp only [ExistsOWF, TM.ExistsOWF, TM.OneWay, efficient_iff hF, TM.computes_iff, secure_iff hF]

theorem plain_iff : ExistsOWF (fun x : Bits => x++x) ↔ TM.ExistsOWF :=
  existence_iff (Poly.append.comp (Poly.ident.pair Poly.ident))

end OWF.Rel
