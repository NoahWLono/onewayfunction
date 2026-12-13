import OWF.Local
import OWF.UProduct

namespace OWF.Univ

/-- Read exactly m coordinates. Missing input bits are false. -/
def padded (y : Bits) (m : Nat) : Bits := (List.range m).map (bit y)

@[simp] theorem padded_length (y : Bits) (m : Nat) : (padded y m).length = m := by
  simp [padded]

@[simp] theorem padded_eq {y : Bits} {m : Nat} (h : y.length = m) : padded y m = y := by
  apply List.ext_getElem (by simp [h])
  intro i _ hi
  simp only [padded, List.getElem_map, List.getElem_range, bit, List.getElem?_eq_getElem hi]
  rfl

private theorem embedded_bit (u v y : Bits) (m k : Nat) :
    bit (u ++ padded y m ++ v) k =
      if k < u.length then bit u k
      else if k - u.length < m then bit y (k - u.length)
      else bit v (k - u.length - m) := by
  rw [List.append_assoc]
  by_cases hu : k < u.length
  · simp only [if_pos hu, bit, List.getElem?_append_left hu]
  · simp only [if_neg hu, bit, List.getElem?_append_right (Nat.le_of_not_gt hu)]
    by_cases hm : k - u.length < m
    · have hp : k - u.length < (padded y m).length := by simpa
      rw [if_pos hm, List.getElem?_append_left hp]
      simp only [padded, List.getElem?_map, List.getElem?_range hm]
      rfl
    · have hp : (padded y m).length ≤ k - u.length := by simp; omega
      rw [if_neg hm, List.getElem?_append_right hp, padded_length]

/-- Restricting a decision tree to a fixed input window preserves its query
bound. A query outside the window has a constant answer. -/
theorem reads_window {f : Bits → Bool} {q : Nat} (hf : Reads q f)
    (u v : Bits) (m : Nat) : Reads q (fun y => f (u ++ padded y m ++ v)) := by
  induction hf with
  | leaf q b => exact .leaf _ _
  | @ask q l r k _ _ il ir =>
    simp only [embedded_bit]
    by_cases hu : k < u.length
    · simp only [if_pos hu]
      split
      · exact ir.combine (.leaf 1 false) (fun a _ => a)
      · exact il.combine (.leaf 1 false) (fun a _ => a)
    · simp only [if_neg hu]
      by_cases hm : k - u.length < m
      · simp only [if_pos hm]
        exact .ask _ il ir
      · simp only [if_neg hm]
        split
        · exact ir.combine (.leaf 1 false) (fun a _ => a)
        · exact il.combine (.leaf 1 false) (fun a _ => a)

/-- Extracting a product coordinate after replacing the challenge in one
fixed window preserves the read bound for every output bit. -/
theorem reads_embedded {A : Bits → Bits} {q : Nat}
    (hA : ∀ j, Reads q (fun y => bit (A y) j)) (u v : Bits) (i m j : Nat) :
    Reads q (fun y => bit (slice i m (A (u ++ padded y m ++ v))) j) := by
  by_cases h : j < m
  · have he (x : Bits) : bit (slice i m x) j = bit x (offset i m + j) := by
      simp only [bit, slice, List.getElem?_take, if_pos h, List.getElem?_drop]
    simp only [he]
    exact reads_window (hA _) u v m
  · have he (x : Bits) : bit (slice i m x) j = false := by
      simp [bit, slice, List.getElem?_take, h]
    simp only [he]
    exact .leaf _ _

end OWF.Univ
