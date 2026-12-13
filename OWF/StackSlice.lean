import OWF.Stacks
import OWF.StackMoves

namespace OWF.Stacks

/-! The first register holds a unary length (its bits are ignored).
    Moving that many symbols off the second register leaves the desired
    suffix there and a reversed prefix in the third register. -/

private def transferHead : Cmd :=
  .test 1 (some true) (.push 2 true) (.push 2 false) ;;ₛ .pop 1

private def splitBody : Cmd := .pop 0 ;;ₛ .test 1 none .skip transferHead

private def splitAtCount : Cmd := .loop 0 splitBody

private theorem transferHead_spec (x y z : Bits) (b : Bool) :
    Exec transferHead (x ::: (b :: y) ::: z ::: empty) (x ::: y ::: (b :: z) ::: empty) 3 := by
  have hp : Exec (.test 1 (some true) (.push 2 true) (.push 2 false))
      (x ::: (b :: y) ::: z ::: empty) (x ::: (b :: y) ::: (b :: z) ::: empty) 2 := by
    have hp' : Exec (.push 2 b) (x ::: (b :: y) ::: z ::: empty)
        (x ::: (b :: y) ::: (b :: z) ::: empty) 1 := by
      simpa using Exec.push (s := x ::: (b :: y) ::: z ::: empty) 2 b
    cases b with
    | false => exact Exec.no (by simp) hp'
    | true => exact Exec.yes rfl hp'
  have ht : Exec (.pop 1) (x ::: (b :: y) ::: (b :: z) ::: empty)
      (x ::: y ::: (b :: z) ::: empty) 1 := by
    simpa using Exec.pop (s := x ::: (b :: y) ::: (b :: z) ::: empty) 1
  exact hp.seq ht

private theorem split_aux (x y z : Bits) :
    Within splitAtCount (x ::: y ::: z ::: empty)
      ([] ::: y.drop x.length ::: ((y.take x.length).reverse ++ z) ::: empty)
      (6*x.length+1) := by
  induction x generalizing y z with
  | nil =>
    simp only [List.length_nil, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append]
    exact ⟨1, Exec.done rfl, by decide⟩
  | cons a x ih =>
    have hp : Exec (.pop 0) ((a::x) ::: y ::: z ::: empty) (x ::: y ::: z ::: empty) 1 := by
      simpa using Exec.pop (s := (a::x) ::: y ::: z ::: empty) 0
    cases y with
    | nil =>
      have hb : Exec splitBody ((a::x) ::: [] ::: z ::: empty) (x ::: [] ::: z ::: empty) 3 :=
        hp.seq (Exec.yes rfl Exec.skip)
      obtain ⟨u, hu, h⟩ := ih [] z
      simp only [List.drop_nil, List.take_nil, List.reverse_nil, List.nil_append] at hu ⊢
      exact ⟨3+u+1, Exec.more (by simp) hb hu, by simp only [List.length_cons]; omega⟩
    | cons b y =>
      have hb : Exec splitBody ((a::x) ::: (b::y) ::: z ::: empty)
          (x ::: y ::: (b::z) ::: empty) 5 :=
        hp.seq (Exec.no (by simp) (transferHead_spec x y z b))
      obtain ⟨u, hu, h⟩ := ih y (b::z)
      simp only [List.length_cons, List.drop_succ_cons, List.take_succ_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨5+u+1, Exec.more (by simp) hb hu, by omega⟩

private theorem split_spec (x y : Bits) : Within splitAtCount (x ::: y ::: empty)
    ([] ::: y.drop x.length ::: (y.take x.length).reverse ::: empty) (6*x.length+1) := by
  simpa [← empty_cons] using split_aux x y []

private theorem return_spec (z : Bits) :
    Within (move 2 0) ([] ::: [] ::: z.reverse ::: empty) (z ::: empty) (5*z.length+1) := by
  have h := move_spec ([] ::: [] ::: z.reverse ::: empty) 2 0 (by decide)
  simp at h
  simpa [← empty_cons] using h

def takeBits : Cmd := splitAtCount ;;ₛ clear 1 ;;ₛ move 2 0

theorem takeBits_spec (x y : Bits) :
    Within takeBits (x ::: y ::: empty) (y.take x.length ::: empty) (100*(x.length+y.length+1)) := by
  let p := y.take x.length
  let s := y.drop x.length
  have hc : Within (clear 1) ([] ::: s ::: p.reverse ::: empty) ([] ::: [] ::: p.reverse ::: empty)
      (2*s.length+1) := by
    simpa using clear_spec ([] ::: s ::: p.reverse ::: empty) 1
  apply ((split_spec x y).seq (hc.seq (return_spec p))).weaken
  simp only [p, s, List.length_take, List.length_drop]
  omega

def dropBits : Cmd := splitAtCount ;;ₛ clear 2 ;;ₛ move 1 2 ;;ₛ move 2 0

theorem dropBits_spec (x y : Bits) :
    Within dropBits (x ::: y ::: empty) (y.drop x.length ::: empty) (100*(x.length+y.length+1)) := by
  let p := y.take x.length
  let s := y.drop x.length
  have hc : Within (clear 2) ([] ::: s ::: p.reverse ::: empty) ([] ::: s ::: [] ::: empty)
      (2*p.length+1) := by
    simpa using clear_spec ([] ::: s ::: p.reverse ::: empty) 2
  have hm : Within (move 1 2) ([] ::: s ::: [] ::: empty) ([] ::: [] ::: s.reverse ::: empty)
      (5*s.length+1) := by
    simpa using move_spec ([] ::: s ::: [] ::: empty) 1 2 (by decide)
  apply ((split_spec x y).seq (hc.seq (hm.seq (return_spec s)))).weaken
  simp only [p, s, List.length_take, List.length_drop]
  omega

end OWF.Stacks
