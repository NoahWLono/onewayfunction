import OWF.UProduct

/-!
The square of the pairing index leaves enough room for each selected
word. Distinct fields therefore use disjoint input positions, even when
the input ends before one of the fields.
-/

namespace OWF.Univ

private def slot (i j : Nat) := (i+j)*(i+j)+i

private theorem square_step (n : Nat) :
    (n+1)*(n+1) = n*n + n + n + 1 := by
  rw [Nat.succ_mul, Nat.mul_succ]
  omega

private theorem slot_step (i j : Nat) : slot i j + 1 ≤ (i+j+1)*(i+j+1) := by
  rw [square_step, slot]
  omega

private theorem slot_lt {i j a b : Nat} (h : i+j < a+b) : slot i j < slot a b := by
  have le := Nat.le_trans (slot_step i j) (Nat.mul_le_mul h h)
  unfold slot at *
  omega

private theorem slots_ne {i j a b : Nat} (hne : (a,b) ≠ (i,j)) : slot a b ≠ slot i j := by
  intro he
  have hs : a + b = i + j := by
    have hl : ¬ a + b < i + j := fun h => (Nat.ne_of_lt (slot_lt h)) he
    have hr : ¬ i + j < a + b := fun h => (Nat.ne_of_lt (slot_lt h)) he.symm
    omega
  rw [slot, slot, hs] at he
  exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))

private theorem offset_end (i j : Nat) :
    offset i j + j ≤ (slot i j + 1)*(slot i j + 1) := by
  have hs : j ≤ slot i j := by
    unfold slot
    by_cases h : i+j = 0
    · omega
    · have := Nat.le_mul_of_pos_right (i+j) (by omega : 0 < i+j)
      omega
  change slot i j * slot i j + j ≤ _
  rw [square_step]
  omega

private theorem offset_disjoint {i j a b : Nat} (hne : (a,b) ≠ (i,j)) :
    offset a b + b ≤ offset i j ∨ offset i j + j ≤ offset a b := by
  rcases Nat.lt_or_gt_of_ne (slots_ne hne) with h | h
  · exact .inl (Nat.le_trans (offset_end a b) (Nat.mul_le_mul h h))
  · exact .inr (Nat.le_trans (offset_end i j) (Nat.mul_le_mul h h))

theorem slice_middle {i j : Nat} {u x v : Bits}
    (hu : u.length = offset i j) (hx : x.length = j) :
    slice i j (u ++ x ++ v) = x := by
  rw [slice, List.append_assoc, ← hu, List.drop_left, ← hx, List.take_left]

theorem slice_other {i j a b : Nat} {u x y v : Bits}
    (hu : u.length = offset i j) (hx : x.length = j) (hy : y.length = j)
    (hne : (a,b) ≠ (i,j)) :
    slice a b (u ++ x ++ v) = slice a b (u ++ y ++ v) := by
  unfold slice
  rcases offset_disjoint hne with h | h
  · have ho : offset a b ≤ u.length := by omega
    have hb : b ≤ (u.drop (offset a b)).length := by rw [List.length_drop]; omega
    rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length ho,
      List.drop_append_of_le_length ho, List.take_append_of_le_length hb,
      List.take_append_of_le_length hb]
  · let d := offset a b - (offset i j + j)
    have tail (z : Bits) (hz : z.length = j) :
        (u ++ z ++ v).drop (offset a b) = v.drop d := by
      have e : offset a b = (u ++ z).length + d := by
        rw [List.length_append, hu, hz]
        unfold d
        omega
      rw [e, List.drop_append]
    rw [tail x hx, tail y hy]

/-- The entire length-m field at fixed row i fits within (m+2)^8
    as soon as m reaches i. -/
theorem offset_bound (i : Nat) : ∃ N, ∀ m, N ≤ m → offset i m + m ≤ (m+2)^8 := by
  refine ⟨i, fun m hm => ?_⟩
  have hs : i + m + 1 ≤ (m+2)^2 := by
    rw [Nat.pow_two, square_step]
    omega
  have hp := Nat.le_trans (slot_step i m) (Nat.mul_le_mul hs hs)
  have hr := Nat.le_trans (offset_end i m) (Nat.mul_le_mul hp hp)
  rw [show 8 = (2*2)*2 by decide, Nat.pow_mul, Nat.pow_mul, Nat.pow_two, Nat.pow_two]
  exact hr

end OWF.Univ
