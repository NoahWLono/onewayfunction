import OWF.StackLoop
import OWF.StackPrim
import OWF.StackTape
import OWF.TapeSim

namespace OWF

/-- Compilation with register cleanup and bounds on all inputs up to n. -/
theorem Stacks.builds_of_poly {X Y : Type} [Represent X] [Represent Y]
    {f : X → Y} (hf : Poly f) : Stacks.Builds f := by
  induction hf with
  | ident => exact .ident
  | fst => exact .fst
  | snd => exact .snd
  | pair _ _ h g => exact h.pair g
  | comp _ _ h g => exact h.comp g
  | const s => exact .constant s
  | flag b => exact .constant b
  | branch _ _ _ p h g => exact p.branch h g
  | eqB => exact .eqB
  | size => exact .size
  | append => exact .append
  | take => exact .take
  | drop => exact .drop
  | smash => exact .smash
  | loop _ _ _ _ hb t i c s => exact .loop t i c s hb

namespace TM

theorem of_poly {f : Bits → Bits} (hf : Poly f) : Computes f := by
  obtain ⟨c,p,hp,hc⟩ := Stacks.builds_of_poly hf
  obtain ⟨M,hM⟩ := Stacks.compile_two c
  obtain ⟨k,hk⟩ := (VM.Rate.const 2).mul hp
  refine ⟨M,k,fun x => ?_⟩
  obtain ⟨t,hex,ht⟩ := (hc x.length x (Nat.le_refl _)).2
  obtain ⟨u,hu,hh,he⟩ := hM x (f x) t hex
  exact ⟨u,Nat.le_trans hu (Nat.le_trans (Nat.mul_le_mul_left _ ht) (hk x.length)),hh,he⟩

/-- Exact equality of the polynomial-time classes on binary words. -/
theorem computes_iff {f : Bits → Bits} : Computes f ↔ Poly f := ⟨to_poly,of_poly⟩

end TM
end OWF
