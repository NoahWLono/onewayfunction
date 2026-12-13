import OWF.IPMask

namespace OWF.IP

/-- Apply the inner-product mask to the longest prefix of length 4k+1,
leaving at most three trailing bits unchanged. The empty string stays empty. -/
def trimMask (x : Bits) :=
  let t := 4*((x.length-1)/4)+1
  mask (x.take t) ++ x.drop t

@[simp] theorem trimMask_length (x : Bits) : (trimMask x).length = x.length := by
  simp only [trimMask, List.length_append, mask_length, List.length_take, List.length_drop]
  omega

theorem trimMask_eq {k : Nat} (x v : Bits) (hx : x.length = 4*k+1) (hv : v.length < 4) :
    trimMask (x++v) = mask x ++ v := by
  have he : 4*(((x++v).length-1)/4)+1 = x.length := by rw [List.length_append]; omega
  simp only [trimMask, he, List.take_left, List.drop_left]

@[simp] theorem trimMask_inv (x : Bits) : trimMask (trimMask x) = x := by
  by_cases h : x.length = 0
  · rw [List.length_eq_zero_iff.mp h]
    rfl
  let k := (x.length-1)/4
  let t := 4*k+1
  have hx : (x.take t).length = 4*k+1 := by
    rw [List.length_take]
    unfold t k
    omega
  have hv : (x.drop t).length < 4 := by
    rw [List.length_drop]
    unfold t k
    omega
  calc
    trimMask (trimMask x) = trimMask (mask (x.take t) ++ x.drop t) := rfl
    _ = mask (mask (x.take t)) ++ x.drop t :=
      trimMask_eq _ _ ((mask_length _).trans hx) hv
    _ = x := by rw [mask_mask, List.take_append_drop]

private theorem half_arg {f : Bits → Nat} (hf : UPoly f) :
    UPoly (fun x => f x / 2) := by
  have h := poly_half.comp (a := fun x => unary (f x)) hf
  simpa only [unary_length] using h

theorem poly_trimMask : Poly trimMask := by
  have hd := (UPoly.len (X := Bits) Poly.ident).sub (UPoly.const 1)
  have hq : UPoly (fun x : Bits => (x.length-1)/4) := by
    have he (n : Nat) : n/2/2 = n/4 := by omega
    simpa only [he] using half_arg (half_arg hd)
  have ht := ((UPoly.const 4).mul hq).add (UPoly.const 1)
  have hp := Poly.pair ht Poly.ident
  unfold trimMask
  simpa only [unary_length] using
    Poly.append.comp ((poly_mask.comp (Poly.take.comp hp)).pair (Poly.drop.comp hp))

end OWF.IP
