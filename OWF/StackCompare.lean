import OWF.Stacks
import OWF.StackMoves

namespace OWF.Stacks

private def popBoth : Cmd := .pop 0 ;;ₛ .pop 1

/-- Stop the outer loop by emptying register zero. Leave a nonempty
    register one to record the mismatch, even if it was empty. -/
private def mismatch : Cmd := clear 0 ;;ₛ clear 1 ;;ₛ .push 1 true

private def compareStep : Cmd :=
  .test 0 (some true)
    (.test 1 (some true) popBoth mismatch)
    (.test 1 (some false) popBoth mismatch)

/-- Pop matching leading bits. After the first stack empties, equality
    holds exactly when the second stack is also empty. -/
def compareBits : Cmd :=
  .loop 0 compareStep ;;ₛ .test 1 none (.push 0 true) (clear 1)

private theorem step_equal (b : Bool) (x y : Bits) :
    Exec compareStep ((b::x) ::: (b::y) ::: empty) (x ::: y ::: empty) 4 := by
  have h : Exec popBoth ((b::x) ::: (b::y) ::: empty) (x ::: y ::: empty) 2 := by
    have hx : Exec (.pop 0) ((b::x) ::: (b::y) ::: empty) (x ::: (b::y) ::: empty) 1 := by
      simpa using Exec.pop (s := (b::x) ::: (b::y) ::: empty) 0
    have hy : Exec (.pop 1) (x ::: (b::y) ::: empty) (x ::: y ::: empty) 1 := by
      simpa using Exec.pop (s := x ::: (b::y) ::: empty) 1
    exact hx.seq hy
  cases b
  · exact .no (by simp) (.yes rfl h)
  · exact .yes rfl (.yes rfl h)

private theorem step_unequal (b : Bool) (x y : Bits) (hne : y.head? ≠ some b) :
    Within compareStep ((b::x) ::: y ::: empty) ([] ::: [true] ::: empty)
      (2*(b::x).length + 2*y.length + 5) := by
  have h₀ := clear_spec ((b::x) ::: y ::: empty) 0
  have h₁ := clear_spec ([] ::: y ::: empty) 1
  have h₂ := Exec.push (s := [] ::: [] ::: empty) 1 true
  simp only [cons_zero, cons_succ, put_zero, put_succ] at h₀ h₁ h₂
  obtain ⟨t,ht,hxt⟩ := h₀
  obtain ⟨u,hu,hyu⟩ := h₁
  have h : Exec mismatch ((b::x) ::: y ::: empty) ([] ::: [true] ::: empty)
      (t+(u+1)) := ht.seq (hu.seq h₂)
  refine ⟨t+(u+1)+1+1, ?_, by omega⟩
  cases b
  · exact .no (by simp) (.no hne h)
  · exact .yes rfl (.no hne h)

private theorem compare_loop (x y : Bits) :
    ∃ z : Bits, Within (.loop 0 compareStep) (x ::: y ::: empty) ([] ::: z ::: empty)
      (8*(x.length+y.length+1)) ∧ (z = [] ↔ x = y) ∧ z.length ≤ y.length+1 := by
  induction x generalizing y with
  | nil =>
    refine ⟨y, ⟨1, .done rfl, by omega⟩, eq_comm, Nat.le_succ _⟩
  | cons b x ih =>
    by_cases h : y.head? = some b
    · obtain ⟨ys,rfl⟩ : ∃ ys : Bits, y = b::ys := by
        cases y with
        | nil => contradiction
        | cons c ys => exact ⟨ys, by rw [show c = b from Option.some.inj h]⟩
      obtain ⟨z,⟨u,hu,hle⟩,he,hl⟩ := ih ys
      refine ⟨z, ⟨_, .more (by simp) (step_equal b x ys) hu, ?_⟩, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simpa using he
      · simp only [List.length_cons]; omega
    · obtain ⟨u,hu,hle⟩ := step_unequal b x y h
      have ne : b::x ≠ y := fun e => h (by rw [← e]; rfl)
      refine ⟨[true], ⟨_, .more (by simp) hu (.done rfl), ?_⟩, by simp [ne], by simp⟩
      omega

theorem compareBits_spec (x y : Bits) :
    Within compareBits (x ::: y ::: empty) ((if x = y then [true] else []) ::: empty)
      (100*(x.length+y.length+1)) := by
  obtain ⟨z,⟨t,ht,hle⟩,he,hz⟩ := compare_loop x y
  by_cases h : x = y
  · rw [if_pos h]
    have : z = [] := he.mpr h
    subst z
    have hpush : Exec (.push 0 true) ([] ::: [] ::: empty) ([true] ::: empty) 1 := by
      have hp := Exec.push (s := [] ::: [] ::: empty) 0 true
      rw [cons_zero, put_zero] at hp
      simpa only [← empty_cons] using hp
    exact ⟨_, ht.seq (.yes rfl hpush), by omega⟩
  · rw [if_neg h]
    have hne : z.head? ≠ none := by
      cases z with
      | nil => exact False.elim (h (he.mp rfl))
      | cons => simp
    have hclear := clear_spec ([] ::: z ::: empty) 1
    simp only [cons_succ, cons_zero, put_succ, put_zero] at hclear
    have hout : ([] ::: [] ::: empty) = ([] ::: empty) := congrArg (cons []) empty_cons.symm
    rw [hout] at hclear
    obtain ⟨u,hu,hle'⟩ := hclear
    exact ⟨_, ht.seq (.no hne hu), by omega⟩

end OWF.Stacks
