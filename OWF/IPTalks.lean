import OWF.LinearHash

namespace OWF.IP

/-- Deterministic two-party protocols of fixed depth. Each internal
node tests an arbitrary predicate of one party's local input. -/
inductive Talks : Nat → (Bits → Bits → Bool) → Prop
  | done (v : Bool) : Talks 0 (fun _ _ => v)
  | alice {q : Nat} (g : Bits → Bool) {a b : Bits → Bits → Bool} :
      Talks q a → Talks q b → Talks (q+1) (fun x y => if g x then a x y else b x y)
  | bob {q : Nat} (g : Bits → Bool) {a b : Bits → Bits → Bool} :
      Talks q a → Talks q b → Talks (q+1) (fun x y => if g y then a x y else b x y)

/-- Flipping the output at the leaves does not require another message. -/
theorem flip {q : Nat} {F : Bits → Bits → Bool} (h : Talks q F) (v : Bool) :
    Talks q (fun x y => v ^^ F x y) := by
  have hx (c a b : Bool) : (v ^^ (if c then a else b)) = if c then v ^^ a else v ^^ b := by
    cases c <;> rfl
  induction h with
  | done u => exact .done (v ^^ u)
  | alice g _ _ ih₁ ih₂ => simp only [hx]; exact .alice g ih₁ ih₂
  | bob g _ _ ih₁ ih₂ => simp only [hx]; exact .bob g ih₁ ih₂

end OWF.IP
