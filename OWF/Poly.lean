import OWF.Basic

namespace OWF

def unary (n : Nat) : Bits := List.replicate n true

@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by simp [unary]

def iterateBits {X : Type} (step : X × Bits → Bits) (x : X) (s : Bits) : Nat → Bits
  | 0 => s
  | i+1 => step (x, iterateBits step x s i)

/-- Data layouts are explicit, including at intermediate types in compositions.
The layout selects a concrete representation independently of the program. -/
inductive Value where
  | bits : Bits → Value
  | flag : Bool → Value
  | pair : Value → Value → Value

class Represent (X : Type) where
  reprVal : X → Value

export Represent (reprVal)

instance : Represent Bits := ⟨Value.bits⟩
instance : Represent Bool := ⟨Value.flag⟩
instance {X Y : Type} [Represent X] [Represent Y] : Represent (X × Y) :=
  ⟨fun p => .pair (reprVal p.1) (reprVal p.2)⟩

/-- A function algebra with length-bounded iteration. The bound is itself
    a program on the original input, independent of the evolving register. -/
inductive Poly : {X Y : Type} → [Represent X] → [Represent Y] → (X → Y) → Prop where
  | ident {X} [Represent X] : Poly (fun x : X => x)
  | fst {X Y} [Represent X] [Represent Y] : Poly (fun p : X × Y => p.1)
  | snd {X Y} [Represent X] [Represent Y] : Poly (fun p : X × Y => p.2)
  | pair {X Y Z} [Represent X] [Represent Y] [Represent Z] {f : X → Y} {g : X → Z} : Poly f → Poly g → Poly (fun x => (f x, g x))
  | comp {X Y Z} [Represent X] [Represent Y] [Represent Z] {f : Y → Z} {g : X → Y} : Poly f → Poly g → Poly (fun x => f (g x))
  | const {X} [Represent X] (s : Bits) : Poly (fun _ : X => s)
  | flag {X} [Represent X] (b : Bool) : Poly (fun _ : X => b)
  | branch {X Y} [Represent X] [Represent Y] {p : X → Bool} {f g : X → Y} : Poly p → Poly f → Poly g →
      Poly (fun x => if p x then f x else g x)
  | eqB : Poly (fun p : Bits × Bits => decide (p.1 = p.2))
  | size : Poly (fun x : Bits => unary x.length)
  | append : Poly (fun p : Bits × Bits => p.1 ++ p.2)
  | take : Poly (fun p : Bits × Bits => p.2.take p.1.length)
  | drop : Poly (fun p : Bits × Bits => p.2.drop p.1.length)
  | smash : Poly (fun p : Bits × Bits => unary (p.1.length * p.2.length))
  | loop {X} [Represent X] {ticks init cap : X → Bits} {step : X × Bits → Bits} :
      Poly ticks → Poly init → Poly cap → Poly step →
      (∀ x i, i ≤ (ticks x).length →
        (iterateBits step x (init x) i).length ≤ (cap x).length) →
      Poly (fun x => iterateBits step x (init x) (ticks x).length)

theorem Poly.conj {X : Type} [Represent X] {p q : X → Bool} (hp : Poly p) (hq : Poly q) :
    Poly (fun x => p x && q x) := by
  simpa using Poly.branch hp hq (Poly.flag false)

end OWF
