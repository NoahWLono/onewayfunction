import OWF.UMachine
import OWF.Growth

namespace OWF.VM

/-- Simultaneous bounds on transition count and every visited state size. -/
inductive Runs : Bits → Bits → Nat → Nat → Prop
  | stop {x t L} : x.length ≤ L → Runs x x t L
  | next {x y z t L} : vmStep x = y → x.length ≤ L → Runs y z t L → Runs x z (t+1) L

namespace Runs

variable {x y z : Bits} {t u L M : Nat}

theorem last (h : Runs x y t L) : y.length ≤ L := by
  induction h with
  | stop h => exact h
  | next _ _ _ ih => exact ih

theorem widen (h : Runs x y t L) (ht : t ≤ u) (hl : L ≤ M) : Runs x y u M := by
  induction h generalizing u with
  | stop h => exact .stop (Nat.le_trans h hl)
  | next he hx _ ih =>
    cases u with
    | zero => omega
    | succ u => exact .next he (by omega) (ih (by omega) hl)

theorem one (eq : vmStep x = y) : Runs x y 1 (max x.length y.length) :=
  .next eq (by omega) (.stop (by omega))

theorem concat (a : Runs x y t L) (b : Runs y z u M) : Runs x z (t+u) (max L M) := by
  induction a with
  | stop _ => exact b.widen (by omega) (by omega)
  | next e h _ ih =>
    rw [Nat.succ_add]
    exact .next e (by omega) (ih b)

end Runs

def Rate (p : Nat → Nat) := ∃ e, ∀ n : Nat, p n ≤ (n+2)^e

theorem rate_iff {p : Nat → Nat} :
    Rate p ↔ Bound (fun x : Bits => p x.length) := by
  constructor
  · rintro ⟨e,h⟩; exact ⟨e,fun x => h x.length⟩
  · rintro ⟨e,h⟩
    exact ⟨e,fun n => by simpa using h (unary n)⟩

namespace Rate
variable {p q : Nat → Nat}
theorem base : Rate (fun n => n) := ⟨1,fun n => by simp⟩
theorem const (a : Nat) : Rate (fun _ => a) := rate_iff.mpr (Bound.const _)
theorem add (a : Rate p) (b : Rate q) : Rate (fun n => p n + q n) :=
  rate_iff.mpr ((rate_iff.mp a).add (rate_iff.mp b))
theorem mul (a : Rate p) (b : Rate q) : Rate (fun n => p n * q n) :=
  rate_iff.mpr ((rate_iff.mp a).mul (rate_iff.mp b))
theorem comp (a : Rate p) (b : Rate q) : Rate (fun n => p (q n)) := by
  obtain ⟨e,h⟩ := a
  obtain ⟨d,g⟩ := b.add (Rate.const 2)
  exact ⟨d*e,fun n => by rw [Nat.pow_mul]; exact Nat.le_trans (h _) (Nat.pow_le_pow_left (g n) _)⟩
end Rate

def encode : Value → Bits
  | .bits s => s
  | .flag b => if b then [true] else []
  | .pair a b => joinB (encode a) (encode b)

def enc {X : Type} [Represent X] (x : X) := encode (reprVal x)

@[simp] theorem enc_pair {X Y : Type} [Represent X] [Represent Y] (x : X) (y : Y) :
    enc (x,y) = joinB (enc x) (enc y) := rfl
@[simp] theorem enc_bits (x : Bits) : enc x = x := rfl
@[simp] theorem enc_flag (b : Bool) : enc b = if b then [true] else [] := rfl

theorem state_length (c a s : Bits) :
    (state c a s).length = 2*c.length + 1 + (2*a.length+1+s.length) := by
  simp [state]

theorem instr_length (i : Nat) (a c : Bits) :
    (instr i a c).length = 2*(2*i+1+a.length)+1+c.length := by
  simp [instr]

variable {X Y Z : Type} [Represent X] [Represent Y] [Represent Z]

def Compiles (f : X → Y) : Prop :=
  ∀ k : Bits, ∃ c : Bits, ∃ p : Nat → Nat, Rate p ∧
    ∀ n (x : X) (s : Bits), (enc x).length ≤ n →
      Runs (state c (enc x) s) (state k (enc (f x)) s) (p n) (p n + s.length)

theorem out_le {c k x y s : Bits} {p : Nat}
    (h : Runs (state c x s) (state k y s) p (p+s.length)) : y.length ≤ p := by
  have := h.last
  rw [state_length] at this
  omega

theorem primitive {f : X → Y} (op : Nat) (arg : Bits)
    (h : ∀ k x s, vmStep (state (instr op arg k) (enc x) s) = state k (enc (f x)) s)
    (p : Nat → Nat) (hp : Rate p)
    (hs : ∀ n x, (enc x).length ≤ n → (enc (f x)).length ≤ p n) : Compiles f := by
  intro k
  let c := instr op arg k
  refine ⟨c,_, ((Rate.const 2).mul (Rate.base.add hp)).add
    (Rate.const (2*c.length+2*k.length+2)), fun n x s hx => ?_⟩
  have := hs n x hx
  apply (Runs.one (h k x s)).widen
  · omega
  · change max (state c (enc x) s).length (state k (enc (f x)) s).length ≤ _
    simp only [state_length]
    omega

end OWF.VM
