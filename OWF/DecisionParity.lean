import OWF.DecisionEquiv
import OWF.ULocal

namespace OWF.DecisionGame

/-- The first hidden bit is the parity of the entire difference string.
A tree that probes fewer than t bits predicts it correctly exactly half
the time, even with adaptive choice of the probes. -/
theorem parity_hits {q t : Nat} {G : Bits → Bool} (hg : Reads q G) (ht : q < t) :
    2 * W t (fun x => if G (diff x) = bit x 0 then 1 else 0) = 2^t := by
  have hs : ∀ x ∈ words t, ∀ i ∈ List.range t,
      i < x.length ∧ flip (i+1) x ∈ words t ∧ bit (flip (i+1) x) 0 = !(bit x 0) := by
    intro x hx i hi
    have hx' := mem_words.mp hx
    have hi' := List.mem_range.mp hi
    refine ⟨by omega, mem_words.mpr (by simp [hx']), ?_⟩
    rw [bit_flip _ _ _ (by omega), if_pos (Nat.succ_pos _)]
  have hh := (hg.balanced (fun x => bit x 0) (words t) (List.range t)
    (words_nodup t) List.nodup_range (by simpa using ht) hs).half
  rw [words_length] at hh
  have he : (fun x => if G (diff x) = bit x 0 then 1 else 0) =
      (fun x => if !(G (diff x) ^^ bit x 0) then 1 else 0) := by
    funext x
    cases G (diff x) <;> cases bit x 0 <;> rfl
  rw [he, W, sum_map_indicator]
  exact hh

/-- Fixed surrounding bits do not help a bounded-query classifier. -/
theorem wrapped_hits {q t : Nat} {G : Bits → Bool} (hg : Reads q G) (ht : q < t)
    (a b : Bits) :
    2 * W t (fun x => if G (a ++ diff x ++ b) = bit x 0 then 1 else 0) = 2^t := by
  have hh := parity_hits (Univ.reads_window hg a b t) ht
  refine Eq.trans ?_ hh
  apply congrArg (2 * ·)
  unfold W
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have hlen : (diff x).length = t := by rw [diff_length,mem_words.mp hx]
  rw [Univ.padded_eq hlen]

end OWF.DecisionGame
