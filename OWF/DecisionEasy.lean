import OWF.DecisionEquiv
import OWF.Difference

namespace OWF.DecisionGame

/-- Decode the observed image and read the position specified by the
    public prefix. Appending one true bit per decoded bit handles the right
    boundary, while leaving the empty word unchanged. -/
def decodeBy (inv : Bits → Bits) (y : Bits) : Bool :=
  let x := inv (fstB (sndB y))
  bit (x ++ unary x.length) (sndB (sndB y)).length

theorem poly_decodeBy {inv : Bits → Bits} (hi : Poly inv) : Poly (decodeBy inv) := by
  have hx := hi.comp (poly_fstB.comp poly_sndB)
  exact BitGame.poly_bit.comp
    ((Poly.append.comp (hx.pair (Poly.size.comp hx))).pair (poly_sndB.comp poly_sndB))

private theorem index_bound (n : Nat) (a : Bits) : Keys.index n a ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Keys.index]; split <;> omega

/-- A nonempty first field requires a leading one, even when the rest of
    the string is not a canonical pair encoding. -/
private theorem first_mark (s : Bits) (h : fstB s ≠ []) : bit s 0 = true := by
  cases s with
  | nil => exact False.elim (h rfl)
  | cons b s =>
    cases b with
    | false => exact False.elim (h (fstB_joinB [] s))
    | true => rfl

private theorem recover (z : Bits) (n : Nat) (hlo : n^2 ≤ z.length)
    (hhi : z.length < (n+1)^2) :
    let i := Keys.index n (fstB (z.drop n))
    bit (z.take n ++ unary n) i = bit z i := by
  let i := Keys.index n (fstB (z.drop n))
  have hn : n ≤ z.length := Nat.le_trans (Nat.le_pow (by decide)) hlo
  have ht : (z.take n).length = n := by simp [Nat.min_eq_left hn]
  have hi : i ≤ n := index_bound _ _
  change bit (z.take n ++ unary n) i = bit z i
  rcases Nat.lt_or_eq_of_le hi with hlt | he
  · unfold bit
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · rw [he]
    by_cases hz : n = 0
    · rw [hz] at hhi ⊢
      have hnil : z = [] := List.length_eq_zero_iff.mp (by simpa using hhi)
      rw [hnil]
      rfl
    · have hkey : fstB (z.drop n) ≠ [] := by
        intro h
        have h₀ : Keys.index n [] = 0 := Keys.index_code 0 n (Nat.zero_le _)
        unfold i at he
        rw [h, h₀] at he
        exact hz he.symm
      have hmark := first_mark _ hkey
      simp only [bit, List.getElem?_drop, Nat.add_zero] at hmark
      unfold bit
      rw [List.getElem?_append_right (by omega), ht, Nat.sub_self, hmark]
      simp [unary, List.getElem?_replicate, Nat.pos_of_ne_zero hz]

theorem decodeBy_correct {f inv : Bits → Bits} (h : ∀ x, inv (f x) = x) (z : Bits) :
    decodeBy inv (BitGame.publicView f z) = BitGame.secret z := by
  let n := Amp.base 0 z.length
  have hlo : n^2 ≤ z.length := (Amp.base_spec 0 z.length).1
  have hhi : z.length < (n+1)^2 := (Amp.base_spec 0 z.length).2
  have hn : n ≤ z.length := Nat.le_trans (Nat.le_pow (by decide)) hlo
  have hi := index_bound n (fstB (z.drop n))
  unfold n at hn hi
  simp only [decodeBy,BitGame.publicView,Keys.packed,BitGame.family,BitGame.view,
    BitGame.secret,fstB_joinB,sndB_joinB,h,List.length_take,
    Nat.min_eq_left hn,Nat.min_eq_left hi]
  exact recover z n hlo hhi

def decodeDiff := decodeBy suffixXor

theorem poly_decodeDiff : Poly decodeDiff := poly_decodeBy poly_suffixXor

theorem decodeDiff_correct (z : Bits) :
    decodeDiff (BitGame.publicView diff z) = BitGame.secret z :=
  decodeBy_correct suffixXor_diff z

/-- The bit experiment for adjacent differences admits exact, efficient
    prediction on every source word, including noncanonical keys. -/
theorem easy_secret :
    ∃ D : Bits → Bool, Poly D ∧ ∀ z : Bits, D (BitGame.publicView diff z) = BitGame.secret z :=
  ⟨decodeDiff, poly_decodeDiff, decodeDiff_correct⟩

end OWF.DecisionGame
