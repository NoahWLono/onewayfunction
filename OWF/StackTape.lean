import OWF.Tape
import OWF.Stacks

namespace OWF.Stacks

/-! Compilation of register stacks to a finite list of tape instructions.
A stack's top is the current cell. All occupied cells extend to its right,
and cells strictly to its left are blank. -/

private def size : Cmd → Nat
  | .skip => 1
  | .push _ _ | .pop _ => 2
  | .seq a b => size a + size b
  | .test _ _ a b => 1 + (size a + size b)
  | .loop _ a => 1 + size a

/-- Emit the command at address pc, passing control to exit after it runs.
    The loop body returns directly to the test. -/
def emit : Cmd → Nat → Nat → TM.Machine
  | .skip, _, exit => [.jump exit]
  | .push i b, pc, exit => [.left i (pc+1), .write i (some b) exit]
  | .pop i, pc, exit => [.write i none (pc+1), .right i exit]
  | .seq a b, pc, exit =>
    emit a pc (pc + size a) ++ emit b (pc + size a) exit
  | .test i c a b, pc, exit =>
    .test i c (pc+1) (pc+1+size a) ::
      (emit a (pc+1) exit ++ emit b (pc+1+size a) exit)
  | .loop i a, pc, exit => .test i none exit (pc+1) :: emit a (pc+1) pc

private theorem emit_length (c : Cmd) (pc exit : Nat) :
    (emit c pc exit).length = size c := by
  induction c generalizing pc exit <;> simp [emit, size, *, Nat.add_comm]

private def AtCode (M : TM.Machine) (pc : Nat) (l : TM.Machine) : Prop :=
  ∀ (j : Nat) (o : TM.Op), l[j]? = some o → TM.fetch M (pc + j) = o

private theorem AtCode.head {M pc o os} (h : AtCode M pc (o :: os)) : TM.fetch M pc = o :=
  h 0 o rfl

private theorem AtCode.tail {M pc o os} (h : AtCode M pc (o :: os)) : AtCode M (pc+1) os := by
  intro j q hj
  rw [show pc+1+j = pc+(j+1) by omega]
  exact h (j+1) q hj

private theorem AtCode.left {M pc a b} (h : AtCode M pc (a ++ b)) : AtCode M pc a := by
  intro j o hj
  obtain ⟨hjl, _⟩ := List.getElem?_eq_some_iff.mp hj
  apply h
  rw [List.getElem?_append_left hjl, hj]

private theorem AtCode.right {M pc a b} (h : AtCode M pc (a ++ b)) :
    AtCode M (pc+a.length) b := by
  intro j o hj
  rw [Nat.add_assoc]
  apply h
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hj]

private def bank (s : Regs) : TM.Bank := fun i => TM.word (s i)

private theorem head_word (s : Regs) (i : Nat) :
    (bank s i).read = (s i).head? := by
  unfold bank
  cases s i <;> rfl

private theorem write_twice (s : Regs) (i : Nat) (v : TM.Tape) (f : TM.Tape → TM.Tape)
    (w : Bits) (h : f v = TM.word w) :
    TM.put (TM.put (bank s) i v) i (f (TM.put (bank s) i v i)) = bank (put s i w) := by
  funext j
  by_cases he : j = i <;> simp [TM.put, bank, put, he, h]

private theorem push_tape (x : Bits) (b : Bool) :
    (TM.word x).goLeft.write (some b) = TM.word (b :: x) := by
  cases x <;> rfl

private theorem pop_tape (x : Bits) :
    ((TM.word x).write none).goRight = TM.word x.tail := by
  cases x with
  | nil => rfl
  | cons a xs => cases xs <;> rfl

private def Reaches (M : TM.Machine) (p q : TM.Config) (t : Nat) : Prop :=
  ∃ u, u ≤ t ∧ TM.run M p u = q

private theorem run_add (M : TM.Machine) (p : TM.Config) (t u : Nat) :
    TM.run M p (t+u) = TM.run M (TM.run M p t) u := by
  induction u <;> simp [TM.run, *]

private theorem Reaches.seq {M p q r t u} (h : Reaches M p q t) (g : Reaches M q r u) :
    Reaches M p r (t+u) := by
  obtain ⟨a,ha,hp⟩ := h
  obtain ⟨b,hb,hq⟩ := g
  exact ⟨a+b, Nat.add_le_add ha hb, by rw [run_add, hp, hq]⟩

private theorem Reaches.control {M p q r t} (h : TM.step M p = q) (g : Reaches M q r (2*t)) :
    Reaches M p r (2*(t+1)) := by
  obtain ⟨u, hu, hq⟩ := g
  exact ⟨1+u, by omega, by rw [run_add, TM.run, TM.run, h, hq]⟩

private theorem test_step {M : TM.Machine} {pc i a b : Nat} {c : TM.Cell}
    (h : TM.fetch M pc = .test i c a b) (s : Regs) :
    TM.step M (pc,bank s) = (if (s i).head? = c then a else b,bank s) := by
  simp only [TM.step, h, TM.act, head_word]

private theorem simulate {c : Cmd} {s z : Regs} {t : Nat} (h : Exec c s z t)
    (M : TM.Machine) (pc exit : Nat) (hc : AtCode M pc (emit c pc exit)) :
    Reaches M (pc,bank s) (exit,bank z) (2*t) := by
  induction h generalizing pc exit with
  | skip =>
    rw [emit] at hc
    exact ⟨1, by decide, by simp only [TM.run, TM.step, hc.head, TM.act]⟩
  | @push s i b =>
    rw [emit] at hc
    refine ⟨2, Nat.le_refl _, ?_⟩
    simp only [TM.run, TM.step, hc.head, hc.tail.head, TM.act]
    exact congrArg (Prod.mk exit) (write_twice s i (bank s i).goLeft
      (fun v => v.write (some b)) _ (push_tape (s i) b))
  | @pop s i =>
    rw [emit] at hc
    refine ⟨2, Nat.le_refl _, ?_⟩
    simp only [TM.run, TM.step, hc.head, hc.tail.head, TM.act]
    exact congrArg (Prod.mk exit) (write_twice s i ((bank s i).write none)
      TM.Tape.goRight _ (pop_tape (s i)))
  | seq _ _ ih₁ ih₂ =>
    rw [emit] at hc
    have hb := hc.right
    rw [emit_length] at hb
    rw [Nat.mul_add]
    exact (ih₁ _ _ hc.left).seq (ih₂ _ _ hb)
  | @yes s z i c a b t he _ ih =>
    rw [emit] at hc
    have hs := test_step hc.head s
    rw [if_pos he] at hs
    exact Reaches.control hs (ih _ _ hc.tail.left)
  | @no s z i c a b t he _ ih =>
    rw [emit] at hc
    have hs := test_step hc.head s
    rw [if_neg he] at hs
    have hb := hc.tail.right
    rw [emit_length] at hb
    exact Reaches.control hs (ih _ _ hb)
  | @done s i a he =>
    rw [emit] at hc
    have hs := test_step hc.head s
    simp only [he, List.head?_nil, ↓reduceIte] at hs
    exact ⟨1, by decide, hs⟩
  | @more s r z i a t u he _ _ ih₁ ih₂ =>
    have hloop := ih₂ _ _ hc
    rw [emit] at hc
    have hs := test_step hc.head s
    have hne : (s i).head? ≠ none := by simpa
    rw [if_neg hne] at hs
    apply Reaches.control hs
    rw [Nat.mul_add]
    exact (ih₁ _ _ hc.tail).seq hloop

private theorem start_bank (x : Bits) : TM.start x = (0,bank (x ::: empty)) := by
  unfold TM.start
  apply congrArg (Prod.mk 0)
  funext i
  cases i <;> rfl

private theorem decode_word (x : Bits) : TM.decode (TM.word x).right = x := by
  change TM.decode (x.map some) = x
  induction x <;> simp [TM.decode, *]

/-- Compilation uses at most two machine steps per stack operation.
    Control reaches the implicit halt instruction just past the program. -/
theorem compile_two (c : Cmd) :
    ∃ M : TM.Machine, ∀ (x y : Bits) (t : Nat),
      Exec c (x ::: empty) (y ::: empty) t →
      ∃ u, u ≤ 2*t ∧ TM.halted M (TM.run M (TM.start x) u) ∧
        TM.output (TM.run M (TM.start x) u) = y := by
  let M := emit c 0 (size c)
  have atStart : AtCode M 0 M := by
    intro j o hj
    simp [TM.fetch, hj]
  have atEnd : TM.fetch M (size c) = .halt := by
    have hlen : M.length = size c := emit_length _ _ _
    simp [TM.fetch, List.getElem?_eq_none (Nat.le_of_eq hlen)]
  refine ⟨M, fun x y t h => ?_⟩
  obtain ⟨u, hu, hout⟩ := simulate h M 0 (size c) atStart
  refine ⟨u, hu, ?_⟩
  rw [start_bank, hout]
  exact ⟨atEnd, decode_word y⟩

theorem compile (c : Cmd) :
    ∃ M : TM.Machine, ∀ (x y : Bits) (t : Nat),
      Exec c (x ::: empty) (y ::: empty) t →
      ∃ u, u ≤ 5*t ∧ TM.halted M (TM.run M (TM.start x) u) ∧
        TM.output (TM.run M (TM.start x) u) = y := by
  obtain ⟨M, hM⟩ := compile_two c
  refine ⟨M, fun x y t h => ?_⟩
  obtain ⟨u, hu, hhalt, hout⟩ := hM x y t h
  exact ⟨u, by omega, hhalt, hout⟩

end OWF.Stacks
