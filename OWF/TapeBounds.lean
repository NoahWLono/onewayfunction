import OWF.Tape

namespace OWF.TM

/-- All branch destinations are constants of the finite control table.
    A jump past the table is permitted and fetches a halt. -/
private def target : Op → Nat
  | .left _ k | .right _ k | .write _ _ k | .jump k => k
  | .test _ _ a b => max a b
  | .halt => 0

private def ceilingPC : Machine → Nat
  | [] => 0
  | o :: ops => max (target o) (ceilingPC ops)

private theorem fetch_bound (M : Machine) (pc : Nat) :
    target (fetch M pc) ≤ ceilingPC M := by
  induction M generalizing pc with
  | nil => simp [fetch, target, ceilingPC]
  | cons o ops ih =>
    cases pc with
    | zero => exact Nat.le_max_left _ _
    | succ pc => exact Nat.le_trans (ih pc) (Nat.le_max_right _ _)

private theorem step_pc (M : Machine) (p : Config) (hp : p.1 ≤ ceilingPC M) :
    (step M p).1 ≤ ceilingPC M := by
  have h := fetch_bound M p.1
  unfold step
  cases he : fetch M p.1 <;> rw [he] at h <;> simp only [target, act] at *
  all_goals first | assumption | split <;> omega

private def used (u : Tape) := u.left.length + u.right.length

private theorem cons_bound (c : Cell) (xs : List Cell) :
    (consCell c xs).length ≤ xs.length + 1 := by
  unfold consCell
  split <;> simp

private theorem left_bound (u : Tape) : used u.goLeft ≤ used u + 1 := by
  have := cons_bound (hd u.left) u.right
  simp only [used, Tape.goLeft, List.length_tail]
  omega

private theorem right_bound (u : Tape) : used u.goRight ≤ used u + 1 := by
  have := cons_bound u.read u.left
  simp only [used, Tape.goRight, List.length_tail]
  omega

private theorem write_bound (u : Tape) (c : Cell) : used (u.write c) ≤ used u + 1 := by
  have := cons_bound c u.right.tail
  simp only [used, Tape.write, List.length_tail] at *
  omega

private theorem put_bound (s : Bank) (i : Nat) (u : Tape)
    (h : used u ≤ used (s i) + 1) (j : Nat) : used (put s i u j) ≤ used (s j) + 1 := by
  by_cases e : j = i
  · simpa only [put, e, if_pos rfl] using h
  · simp [put, e]

private theorem act_bound (o : Op) (p : Config) (i : Nat) :
    used ((act o p).2 i) ≤ used (p.2 i) + 1 := by
  cases o with
  | left j _ => exact put_bound p.2 j _ (left_bound _) i
  | right j _ => exact put_bound p.2 j _ (right_bound _) i
  | write j c _ => exact put_bound p.2 j _ (write_bound _ c) i
  | test | jump | halt => exact Nat.le_succ _

/-- At every step the control is bounded by a constant of the machine.
    Each tape, including the input tape, grows by at most one cell per step. -/
theorem run_bound (M : Machine) :
    ∃ C : Nat, ∀ (x : Bits) (t : Nat), let p := run M (start x) t
      p.1 ≤ C ∧ ∀ i : Nat, (p.2 i).left.length + (p.2 i).right.length ≤ x.length + t := by
  refine ⟨ceilingPC M, fun x t => ?_⟩
  induction t with
  | zero =>
    refine ⟨Nat.zero_le _, fun i => ?_⟩
    by_cases h : i = 0 <;> simp [run, start, h, word]
  | succ t ih =>
    refine ⟨step_pc M _ ih.1, fun i => ?_⟩
    exact Nat.le_trans (act_bound (fetch M (run M (start x) t).1) _ i)
      (Nat.succ_le_succ (ih.2 i))

/-- Subsequent clock ticks leave a halted configuration unchanged. -/
theorem halted_run {M : Machine} {p : Config} {t n : Nat}
    (h : halted M (run M p t)) (ht : t ≤ n) : run M p n = run M p t := by
  induction ht with
  | refl => rfl
  | step _ ih =>
    unfold halted at h
    rw [run, ih, step, h]
    rfl

end OWF.TM
