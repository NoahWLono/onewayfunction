import OWF.StackCost
import OWF.StackReorder
import OWF.StackPairs

namespace OWF.Stacks
open VM

variable {X Y Z : Type} [Represent X] [Represent Y] [Represent Z]

theorem Builds.fst : Builds (fun p : X × Y => p.1) := by
  refine ⟨splitPair ;;ₛ clear 1,_,
    (Rate.const 110).mul (Rate.base.add (Rate.const 1)),fun n ⟨x,y⟩ hx => ?_⟩
  simp only [enc_pair,joinB_length] at hx
  exact ⟨by dsimp only; omega,
    ((splitPair_spec (enc x) (enc y)).seq (clear_second _ _)).weaken (by omega)⟩

theorem Builds.snd : Builds (fun p : X × Y => p.2) := by
  refine ⟨splitPair ;;ₛ swap01 ;;ₛ clear 1,_,
    (Rate.const 150).mul (Rate.base.add (Rate.const 1)),fun n ⟨x,y⟩ hx => ?_⟩
  simp only [enc_pair,joinB_length] at hx
  exact ⟨by dsimp only; omega,
    ((splitPair_spec (enc x) (enc y)).seq
      ((swap01_spec _ _).seq (clear_second _ _))).weaken (by omega)⟩

theorem Builds.pair {f : X → Y} {g : X → Z} (hf : Builds f) (hg : Builds g) :
    Builds (fun x => (f x,g x)) := by
  obtain ⟨a,p,hp,ha⟩ := hf
  obtain ⟨b,q,hq,hb⟩ := hg
  refine ⟨copy 0 1 2 ;;ₛ lift a ;;ₛ swap01 ;;ₛ lift b ;;ₛ glue,_,
    (Rate.const 150).mul (((Rate.base.add hp).add hq).add (Rate.const 1)),fun n x hx => ?_⟩
  obtain ⟨h1,w1⟩ := ha n x hx
  obtain ⟨h2,w2⟩ := hb n x hx
  refine ⟨by simp only [enc_pair,joinB_length]; omega, ?_⟩
  exact ((dup_spec (enc x)).seq ((w1.lift _).seq ((swap01_spec _ _).seq
    ((w2.lift _).seq (glue_spec _ _))))).weaken (by omega)

end OWF.Stacks
