import OWF.Basic

namespace OWF.Stacks

abbrev Regs := Nat → Bits
def empty : Regs := fun _ => []
def cons (x : Bits) (s : Regs) : Regs
  | 0 => x
  | n+1 => s n

infixr:67 " ::: " => OWF.Stacks.cons

@[simp] theorem cons_zero (x : Bits) (s : Regs) : (x ::: s) 0 = x := rfl
@[simp] theorem cons_succ (x : Bits) (s : Regs) (n : Nat) : (x ::: s) (n+1) = s n := rfl

theorem empty_cons : empty = ([] ::: empty) := by funext i; cases i <;> rfl

def put (s : Regs) (i : Nat) (x : Bits) : Regs := fun j => if j = i then x else s j
@[simp] theorem put_zero (x : Bits) (s : Regs) (y : Bits) :
    put (x ::: s) 0 y = (y ::: s) := by funext j; cases j <;> simp [put]
@[simp] theorem put_succ (x : Bits) (s : Regs) (i : Nat) (y : Bits) :
    put (x ::: s) (i+1) y = (x ::: put s i y) := by
  funext j; cases j <;> simp [put]

inductive Cmd where
  | skip
  | push (i : Nat) (b : Bool)
  | pop (i : Nat)
  | seq (a b : Cmd)
  | test (i : Nat) (sym : Option Bool) (yes no : Cmd)
  | loop (i : Nat) (body : Cmd)

infixr:60 " ;;ₛ " => OWF.Stacks.Cmd.seq

/-- Exact cost, counting pushes, pops and control tests. A skip costs one. -/
inductive Exec : Cmd → Regs → Regs → Nat → Prop
  | skip {s} : Exec .skip s s 1
  | push {s : Regs} (i : Nat) (b : Bool) : Exec (.push i b) s (put s i (b :: s i)) 1
  | pop {s : Regs} (i : Nat) : Exec (.pop i) s (put s i (s i).tail) 1
  | seq {s r z a b t u} : Exec a s r t → Exec b r z u → Exec (.seq a b) s z (t+u)
  | yes {s z : Regs} {i c a b t} : (s i).head? = c → Exec a s z t →
      Exec (.test i c a b) s z (t+1)
  | no {s z : Regs} {i c a b t} : (s i).head? ≠ c → Exec b s z t →
      Exec (.test i c a b) s z (t+1)
  | done {s : Regs} {i a} : s i = [] → Exec (.loop i a) s s 1
  | more {s r z : Regs} {i a t u} : s i ≠ [] → Exec a s r t → Exec (.loop i a) r z u →
      Exec (.loop i a) s z (t+u+1)

def Within (c : Cmd) (s z : Regs) (t : Nat) : Prop := ∃ u, Exec c s z u ∧ u ≤ t

def lift : Cmd → Cmd
  | .skip => .skip
  | .push i b => .push (i+1) b
  | .pop i => .pop (i+1)
  | .seq a b => .seq (lift a) (lift b)
  | .test i c a b => .test (i+1) c (lift a) (lift b)
  | .loop i a => .loop (i+1) (lift a)

end OWF.Stacks

namespace OWF.Stacks

variable {s r z : Regs} {i t u : Nat} {a b : Cmd} {c : Option Bool}

theorem Exec.lift (h : Exec a s z t) (x : Bits) :
    Exec (Stacks.lift a) (x ::: s) (x ::: z) t := by
  induction h with
  | skip => exact .skip
  | @push s i b => simpa [Stacks.lift] using (Exec.push (s := x ::: s) (i+1) b)
  | @pop s i => simpa [Stacks.lift] using (Exec.pop (s := x ::: s) (i+1))
  | seq _ _ ha hb => exact .seq ha hb
  | yes e _ ha => exact .yes e ha
  | no e _ hb => exact .no e hb
  | done e => exact .done e
  | more e _ _ ha hb => exact .more e ha hb

theorem Exec.within (h : Exec a s z t) : Within a s z t := ⟨_,h,Nat.le_refl _⟩
namespace Within

theorem weaken (h : Within a s z t) (e : t ≤ u) : Within a s z u := by
  obtain ⟨_,h,g⟩ := h
  exact ⟨_,h,Nat.le_trans g e⟩

theorem lift (h : Within a s z t) (x : Bits) :
    Within (Stacks.lift a) (x ::: s) (x ::: z) t := by
  obtain ⟨_,h,g⟩ := h
  exact ⟨_,h.lift x,g⟩

theorem skip : Within .skip s s 1 := Exec.skip.within
theorem push (i : Nat) (b : Bool) :
    Within (.push i b) s (put s i (b :: s i)) 1 := (Exec.push i b).within
theorem pop (i : Nat) : Within (.pop i) s (put s i (s i).tail) 1 := (Exec.pop i).within

theorem seq (h : Within a s r t) (g : Within b r z u) :
    Within (a ;;ₛ b) s z (t+u) := by
  obtain ⟨_,h,i⟩ := h
  obtain ⟨_,g,j⟩ := g
  exact ⟨_,h.seq g,Nat.add_le_add i j⟩

theorem yes (e : (s i).head? = c) (h : Within a s z t) :
    Within (.test i c a b) s z (t+1) := by
  obtain ⟨_,h,g⟩ := h
  exact ⟨_,.yes e h,by omega⟩

theorem no (e : (s i).head? ≠ c) (h : Within b s z t) :
    Within (.test i c a b) s z (t+1) := by
  obtain ⟨_,h,g⟩ := h
  exact ⟨_,.no e h,by omega⟩

theorem done (e : s i = []) : Within (.loop i a) s s 1 := (Exec.done e).within

theorem more (e : s i ≠ []) (h : Within a s r t) (g : Within (.loop i a) r z u) :
    Within (.loop i a) s z (t+u+1) := by
  obtain ⟨_,h,i⟩ := h
  obtain ⟨_,g,j⟩ := g
  exact ⟨_,.more e h g,by omega⟩

end Within
end OWF.Stacks
