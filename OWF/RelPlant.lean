import OWF.RelSparse
import OWF.RelQuery

namespace OWF.Rel
open Oracle

def padded (w z : Bits) := (z ++ unary (w.length+w.length)).take (w.length+w.length)

def plant (F : Table) (m : Nat) (T : Table) : Table :=
  fun w => if reserved m w then padded w (T (sndB w)) else F w

@[simp] theorem padded_length (w z : Bits) : (padded w z).length = w.length+w.length := by
  simp only [padded,List.length_take,List.length_append,unary_length]
  omega

theorem padded_take {w z : Bits} (h : z.length ≤ w.length+w.length) :
    (padded w z).take z.length = z := by
  rw [padded,List.take_take,Nat.min_eq_left h,List.take_left]

theorem plant_doubles {F : Table} (hF : Doubles F) (m : Nat) (T : Table) :
    Doubles (plant F m T) := by
  intro w
  rw [plant]
  split
  · exact padded_length _ _
  · exact hF w

theorem plant_sparse (F : Table) (m : Nat) (T : Table) : Sparse m F (plant F m T) := by
  intro w hw
  rw [plant,if_neg hw]

theorem plant_read (F : Table) (m : Nat) {T : Table} (hT : Doubles T) (x : Bits) :
    (plant F m T (address m x)).take (x.length+x.length) = T x := by
  have hr : reserved m (address m x) := by simp [reserved]
  rw [plant,if_pos hr,address_raw,← hT x]
  apply padded_take
  rw [hT,address_length]
  omega

/-- One reserved address and truncation of the reply recover T exactly. -/
theorem plant_efficient (F : Table) (m : Nat) {T : Table} (hT : Doubles T) :
    Efficient (plant F m T) T := by
  let p := fun z : Bits × Bits => z.2.take (z.1 ++ z.1).length
  have hp : Poly p := Poly.take.comp ((Poly.append.comp (Poly.fst.pair Poly.fst)).pair Poly.snd)
  have he (x : Bits) : p (x, plant F m T (address m x)) = T x := by
    simp only [p,List.length_append,plant_read F m hT]
  have h := query_once (plant F m T) (address_poly m) hp (by
    refine ⟨2,fun x => ?_⟩
    rw [he,hT,coins,Nat.pow_two]
    have := Nat.mul_le_mul_left (x.length+2) (show 2 ≤ x.length+2 by omega)
    omega)
  rwa [funext he] at h

end OWF.Rel
