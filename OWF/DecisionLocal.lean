import OWF.DecisionBlock
import OWF.DecisionParity
import OWF.DecisionEmbed

namespace OWF.DecisionGame
open BitGame

/-- On a selected block, the classifier sees exactly one copy of the
    adjacent differences, surrounded by data independent of that block. -/
abbrev Window (f : Bits → Bits) (m j t : Nat) : Prop := Block f diff m j t

/-- The lower bound allows unbounded computation between adaptive probes
    and an unrelated decision tree at every length and random tape. -/
theorem local_gap {f : Bits → Bits} {m n N j t q b : Nat}
    (hm : 8 ≤ m) (hmn : m^2 ≤ n) (hnm : n < (m+1)^2)
    (hn : 4 ≤ n) (hlo : n^2 ≤ N) (hhi : N < (n+1)^2) (hsize : 8*n^5 ≤ 2^n)
    (hw : Window f m j t) (ht : q < t)
    {A : Bits → Bits → Bool} (ha : ∀ r : Bits, r.length = b → Reads q (fun y => A y r)) :
    ¬competitive (exampleView f) exampleLabel N b A (N^6) := by
  apply block_gap hm hmn hnm hn hlo hhi hsize hw (by omega)
  intro r hr a c
  have := wrapped_hits (ha r hr) ht a c
  omega

theorem diff_window (m : Nat) : Window diff m 0 m := by
  refine ⟨by omega,⟨fun z => bit (suffixXor (fstB z)) 0,fun z _ => ?_⟩,?_⟩
  · simp [view]
  intro u v w hu hv
  rw [List.length_eq_zero_iff.mp hu,List.length_eq_zero_iff.mp (show v.length = 0 by omega)]
  refine ⟨unary (2*0+1+(2*m+1+0)) ++ [false] ++ unary 0 ++ [false] ++
    unary m ++ [false],w,fun x hx => ?_⟩
  simp [view,codeAt,joinB,hx,List.append_assoc]; congr 1; omega

end OWF.DecisionGame
