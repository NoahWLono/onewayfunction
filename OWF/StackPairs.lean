import OWF.StackMoves
import OWF.Codec

namespace OWF.Stacks

private def regs4 (a b c d : Bits) : Regs := a ::: b ::: c ::: d ::: empty

private theorem pad (a b : Bits) : regs4 a b [] [] = a ::: b ::: empty := by
  unfold regs4
  rw [← empty_cons, ← empty_cons]

private theorem pad1 (a : Bits) : regs4 a [] [] [] = a ::: empty := by
  rw [pad, ← empty_cons]

private def scan := Cmd.loop 2 (.test 0 (some true)
  (.pop 0 ;;ₛ .push 1 true) (.pop 0 ;;ₛ .pop 2))

private theorem scan_exec (n : Nat) (s t : Bits) :
    Exec scan (regs4 (unary n ++ [false] ++ s) t [true] [])
      (regs4 s (unary n ++ t) [] []) (4*n + 5) := by
  induction n generalizing t with
  | zero =>
    have h := Exec.seq (Exec.pop (s := regs4 (false :: s) t [true] []) 0) (Exec.pop 2)
    simp [regs4] at h
    exact Exec.more (by simp [regs4, unary]) (Exec.no (by simp [regs4, unary]) h) (Exec.done rfl)
  | succ n ih =>
    have h := Exec.seq
      (Exec.pop (s := regs4 (unary (n+1) ++ [false] ++ s) t [true] []) 0) (Exec.push 1 true)
    have ht := ih (true :: t)
    simp [regs4, unary, List.replicate_succ] at h
    rw [show 4*(n+1)+5 = (1+1+1)+(4*n+5)+1 by omega]
    rw [show unary (n+1) ++ t = unary n ++ (true :: t) by
      simp [unary, List.replicate_succ']]
    simp [regs4, unary, List.replicate_succ] at ht ⊢
    exact Exec.more (by simp) (Exec.yes rfl h) ht

private def read02 := Cmd.test 0 (some true) (.push 2 true) (.push 2 false)

private theorem read02_exec (u : Bool) (a b c d : Bits) :
    Exec read02 (regs4 (u :: a) b c d) (regs4 (u :: a) b (u :: c) d) 2 := by
  cases u with
  | false =>
    exact Exec.no (by simp [regs4])
      (by simpa [regs4] using Exec.push (s := regs4 (false :: a) b c d) 2 false)
  | true =>
    exact Exec.yes rfl
      (by simpa [regs4] using Exec.push (s := regs4 (true :: a) b c d) 2 true)

private def peel := Cmd.loop 1 (read02 ;;ₛ .pop 0 ;;ₛ .pop 1)

private theorem peel_exec (x y s : Bits) :
    Exec peel (regs4 (x ++ y) (unary x.length) s [])
      (regs4 y [] (x.reverse ++ s) []) (5*x.length + 1) := by
  induction x generalizing s with
  | nil => simp [unary]; exact Exec.done rfl
  | cons b x ih =>
    have h := Exec.seq (read02_exec b (x ++ y) (true :: unary x.length) s [])
      (Exec.seq (Exec.pop 0) (Exec.pop 1))
    have ht := ih (b :: s)
    rw [List.length_cons, show 5*(x.length+1)+1 = 4+(5*x.length+1)+1 by omega]
    simp [regs4, unary, List.replicate_succ] at h ht ⊢
    exact Exec.more (by simp) h ht

private def measure := Cmd.loop 0 (read02 ;;ₛ .pop 0 ;;ₛ .push 3 true)

private theorem measure_exec (x y s t : Bits) :
    Exec measure (regs4 x y s t)
      (regs4 [] y (x.reverse ++ s) (unary x.length ++ t)) (5*x.length + 1) := by
  induction x generalizing s t with
  | nil => simp [unary]; exact Exec.done rfl
  | cons b x ih =>
    have h := Exec.seq (read02_exec b x y s t) (Exec.seq (Exec.pop 0) (Exec.push 3 true))
    have ht := ih (b :: s) (true :: t)
    rw [List.length_cons, show 5*(x.length+1)+1 = 4+(5*x.length+1)+1 by omega,
      show unary (x.length+1) ++ t = unary x.length ++ (true :: t) by
        simp [unary, List.replicate_succ']]
    simp [regs4] at h ht ⊢
    exact Exec.more (by simp) h ht

/-- Read the prefix length into register 1, then peel exactly that many
    data bits into register 2. Reverse each result into its final place. -/
def splitPair : Cmd :=
  .push 2 true ;;ₛ scan ;;ₛ peel ;;ₛ move 0 3 ;;ₛ move 3 1 ;;ₛ move 2 0

theorem splitPair_spec (x y : Bits) :
    Within splitPair (joinB x y ::: empty) (x ::: y ::: empty) (100*(x.length+y.length+1)) := by
  have h0 := Within.push (s := regs4 (joinB x y) [] [] []) 2 true
  have h1 := (scan_exec x.length (x ++ y) []).within
  have h2 := (peel_exec x y []).within
  have h3 := move_spec (regs4 y [] x.reverse []) 0 3 (by decide)
  have h4 := move_spec (regs4 [] [] x.reverse y.reverse) 3 1 (by decide)
  have h5 := move_spec (regs4 [] y x.reverse []) 2 0 (by decide)
  rw [← pad1 (joinB x y), ← pad x y]
  simp [regs4, joinB] at h0 h1 h2 h3 h4 h5 ⊢
  exact (h0.seq (h1.seq (h2.seq (h3.seq (h4.seq h5))))).weaken (by omega)

/-- Reverse the first field while counting its bits. Transfer its contents,
    delimiter and unary length onto the second field, then restore order. -/
def glue : Cmd :=
  measure ;;ₛ move 2 1 ;;ₛ .push 1 false ;;ₛ move 3 1 ;;ₛ move 1 2 ;;ₛ move 2 0

theorem glue_spec (x y : Bits) :
    Within glue (x ::: y ::: empty) (joinB x y ::: empty) (100*(x.length+y.length+1)) := by
  have h0 := (measure_exec x y [] []).within
  have h1 := move_spec (regs4 [] y x.reverse (unary x.length)) 2 1 (by decide)
  have h2 := Within.push (s := regs4 [] (x ++ y) [] (unary x.length)) 1 false
  have h3 := move_spec (regs4 [] (false :: (x ++ y)) [] (unary x.length)) 3 1 (by decide)
  have h4 := move_spec (regs4 [] (joinB x y) [] []) 1 2 (by decide)
  have h5 := move_spec (regs4 [] [] (joinB x y).reverse []) 2 0 (by decide)
  rw [← pad1 (joinB x y), ← pad x y]
  simp [regs4, joinB, unary] at h0 h1 h2 h3 h4 h5 ⊢
  exact (h0.seq (h1.seq (h2.seq (h3.seq (h4.seq h5))))).weaken (by omega)

end OWF.Stacks
