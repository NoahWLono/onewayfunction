import OWF.StackCost
import OWF.StackPairs
import OWF.StackReorder
import OWF.StackSlice
import OWF.StackUnary
import OWF.StackCompare

namespace OWF.Stacks
open VM

/-- First unpack the two strings. A command that takes linear time on the
two registers thus takes linear time in the original encoded length. -/
private theorem linearBinary {Y : Type} [Represent Y] {f : Bits × Bits → Y} (c : Cmd)
    (h : ∀ x y, Within c (x ::: y ::: empty) (enc (f (x,y)) ::: empty)
      (100*(x.length+y.length+1)))
    (hl : ∀ x y, (enc (f (x,y))).length ≤ x.length + y.length + 1) :
    Builds f := by
  refine ⟨splitPair ;;ₛ c,_,(Rate.const 200).mul Rate.base, ?_⟩
  rintro n ⟨x,y⟩ hn
  simp only [enc_pair, enc_bits, joinB_length] at hn
  have := hl x y
  exact ⟨by omega, ((splitPair_spec x y).seq (h x y)).weaken (by omega)⟩

theorem Builds.eqB : Builds (fun p : Bits × Bits => decide (p.1 = p.2)) := by
  apply linearBinary compareBits
  · intro x y
    simpa only [enc_flag, decide_eq_true_eq] using compareBits_spec x y
  · intro x y
    simp only [enc_flag, decide_eq_true_eq]
    split <;> simp

theorem Builds.size : Builds (fun x : Bits => unary x.length) := by
  refine ⟨sizeBits,_,(Rate.const 100).mul (Rate.base.add (Rate.const 1)), ?_⟩
  intro n x hn
  simp only [enc_bits, unary_length] at hn ⊢
  exact ⟨by omega,(sizeBits_spec x).weaken (by omega)⟩

theorem Builds.append : Builds (fun p : Bits × Bits => p.1 ++ p.2) := by
  apply linearBinary appendBits
  · exact appendBits_spec
  intro x y
  simp

theorem Builds.take : Builds (fun p : Bits × Bits => p.2.take p.1.length) := by
  apply linearBinary takeBits
  · exact takeBits_spec
  intro x y
  simp only [enc_bits, List.length_take]
  omega

theorem Builds.drop : Builds (fun p : Bits × Bits => p.2.drop p.1.length) := by
  apply linearBinary dropBits
  · exact dropBits_spec
  intro x y
  simp only [enc_bits, List.length_drop]
  omega

theorem Builds.smash :
    Builds (fun p : Bits × Bits => unary (p.1.length * p.2.length)) := by
  have hp := Rate.base.add (Rate.const 1)
  refine ⟨splitPair ;;ₛ smashBits,_, ((Rate.const 100).mul Rate.base).add
    (((Rate.const 100).mul hp).mul hp), ?_⟩
  rintro n ⟨x,y⟩ hn
  simp only [enc_pair, enc_bits, joinB_length, unary_length] at hn ⊢
  constructor
  · apply Nat.le_trans _ (Nat.le_add_left _ _)
    exact Nat.mul_le_mul (by omega) (by omega)
  · apply ((splitPair_spec x y).seq (smashBits_spec x y)).weaken
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

end OWF.Stacks
