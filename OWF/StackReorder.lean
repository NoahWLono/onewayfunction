import OWF.StackMoves

namespace OWF.Stacks

/-- Reverse each of the first two stacks into scratch, then reverse back
into the other stack. -/
def swap01 : Cmd := move 0 2 ;;ₛ move 1 3 ;;ₛ move 2 1 ;;ₛ move 3 0

theorem swap01_spec (x y : Bits) :
    Within swap01 (x ::: y ::: empty) (y ::: x ::: empty) (40*(x.length+y.length+1)) := by
  have h1 := move_spec (x ::: y ::: [] ::: [] ::: empty) 0 2 (by decide)
  have h2 := move_spec ([] ::: y ::: x.reverse ::: [] ::: empty) 1 3 (by decide)
  have h3 := move_spec ([] ::: [] ::: x.reverse ::: y.reverse ::: empty) 2 1 (by decide)
  have h4 := move_spec ([] ::: x ::: [] ::: y.reverse ::: empty) 3 0 (by decide)
  simp at h1 h2 h3 h4
  have h := h1.seq (h2.seq (h3.seq h4))
  simp only [← empty_cons] at h
  exact h.weaken (by omega)

/-- Exchange stacks 0 and 2 without inspecting stack 1. -/
def swap02 : Cmd := move 0 3 ;;ₛ move 2 4 ;;ₛ move 3 2 ;;ₛ move 4 0

theorem swap02_spec (x y z : Bits) :
    Within swap02 (x ::: y ::: z ::: empty) (z ::: y ::: x ::: empty)
      (40*(x.length+z.length+1)) := by
  have h1 := move_spec (x ::: y ::: z ::: [] ::: [] ::: empty) 0 3 (by decide)
  have h2 := move_spec ([] ::: y ::: z ::: x.reverse ::: [] ::: empty) 2 4 (by decide)
  have h3 := move_spec ([] ::: y ::: [] ::: x.reverse ::: z.reverse ::: empty) 3 2 (by decide)
  have h4 := move_spec ([] ::: y ::: x ::: [] ::: z.reverse ::: empty) 4 0 (by decide)
  simp at h1 h2 h3 h4
  have h := h1.seq (h2.seq (h3.seq h4))
  simp only [← empty_cons] at h
  exact h.weaken (by omega)

/-- Concatenate the first two stacks by restoring the right operand first. -/
def appendBits : Cmd := move 0 2 ;;ₛ move 1 3 ;;ₛ move 3 0 ;;ₛ move 2 0

theorem appendBits_spec (x y : Bits) :
    Within appendBits (x ::: y ::: empty) ((x++y) ::: empty) (100*(x.length+y.length+1)) := by
  have h1 := move_spec (x ::: y ::: [] ::: [] ::: empty) 0 2 (by decide)
  have h2 := move_spec ([] ::: y ::: x.reverse ::: [] ::: empty) 1 3 (by decide)
  have h3 := move_spec ([] ::: [] ::: x.reverse ::: y.reverse ::: empty) 3 0 (by decide)
  have h4 := move_spec (y ::: [] ::: x.reverse ::: [] ::: empty) 2 0 (by decide)
  simp at h1 h2 h3 h4
  have h := h1.seq (h2.seq (h3.seq h4))
  simp only [← empty_cons] at h
  exact h.weaken (by omega)

end OWF.Stacks
