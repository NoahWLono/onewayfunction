import OWF.DecisionEquiv
import OWF.ULocal

namespace OWF.DecisionGame

private theorem wrapLeft (t : Nat) (f : Bits → Bits) (s : Bits)
    (h : ∃ a b : Bits, ∀ x : Bits, x.length = t → f x = a ++ diff x ++ b) :
    ∃ a b : Bits, ∀ x : Bits, x.length = t → joinB (f x) s = a ++ diff x ++ b := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨unary (a.length + t + b.length) ++ [false] ++ a, b ++ s, fun x hx => ?_⟩
  rw [h x hx, joinB]
  simp only [List.length_append, diff_length, hx, List.append_assoc, Nat.add_assoc]

private theorem wrapRight (t : Nat) (f : Bits → Bits) (s : Bits)
    (h : ∃ a b : Bits, ∀ x : Bits, x.length = t → f x = a ++ diff x ++ b) :
    ∃ a b : Bits, ∀ x : Bits, x.length = t → joinB s (f x) = a ++ diff x ++ b := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨joinB s a,b, fun x hx => ?_⟩
  rw [h x hx]
  simp only [joinB, List.append_assoc]

theorem embed_bit {i t m : Nat} (hi : i < m) (ht : t < m)
    (he : ∀ x : Bits, x.length = t → VM.eval (unary m,unary i,x) = diff x)
    (u v w : Bits) (hu : u.length = Univ.offset i t) (hm : u.length+t+v.length = m) :
    ∃ a b : Bits, ∀ x : Bits, x.length = t →
      joinB (joinB (codeAt (Univ.offset i t))
        (BitGame.view Univ.universal (Univ.offset i t) (u++x++v))) w = a ++ diff x ++ b := by
  have hp (x : Bits) : (u++x++v).take (Univ.offset i t) = u := by
    rw [List.append_assoc, ← hu, List.take_left]
  simp only [BitGame.view, hp]
  have h := wrapLeft t (fun x => Univ.universal (u++x++v)) u (Univ.embeds_diff hi ht he u v hu hm)
  have h' := wrapRight t (fun x => joinB (Univ.universal (u++x++v)) u) (codeAt (Univ.offset i t)) h
  exact wrapLeft _ _ w h'

private theorem slice_first {i t : Nat} (hp : 0 < t) (z : Bits) :
    bit (Univ.slice i t z) 0 = bit z (Univ.offset i t) := by
  simp [Univ.slice,bit,List.getElem?_take,hp]

/-- The finite lookup rule may be expensive. Equality of two views entails
    equality of the embedded difference strings, hence of their first bits. -/
theorem determined_bit {i t m : Nat} (hi : i < m) (ht : t < m)
    (he : ∀ x : Bits, x.length = t → VM.eval (unary m,unary i,x) = diff x)
    (hp : 0 < t) (hfit : Univ.offset i t+t ≤ m) :
    ∃ D : Bits → Bool, ∀ z : Bits, z.length = m →
      D (BitGame.view Univ.universal (Univ.offset i t) z) = bit z (Univ.offset i t) := by
  let a := Univ.offset i t
  let D := fun y : Bits => (words m).any (fun x =>
    decide (Univ.universal x = fstB y) && bit x a)
  have hl (x : Bits) (hx : x.length = m) : (Univ.slice i t x).length = t := by
    simp only [Univ.slice,List.length_take,List.length_drop]
    omega
  refine ⟨D,fun z hz => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [D,BitGame.view,fstB_joinB,List.any_eq_true,mem_words,Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,heq,hb⟩
    have h := Univ.product_eq (E := VM.eval) (x := x) (z := z) (i := i) (j := t)
      (hx.trans hz.symm) heq (by omega) (by omega)
    rw [hx,hz,he _ (hl x hx),he _ (hl z hz)] at h
    rw [← slice_first (i := i) hp z, ← diff_inj h, slice_first hp x]
    exact hb
  · intro hb
    exact ⟨z,hz,rfl,hb⟩

end OWF.DecisionGame
