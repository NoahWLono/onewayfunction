import OWF.RelGeneric
import OWF.RelPositive
import OWF.RelPrefix

namespace OWF.Rel
open Oracle

/-- The two explicit extensions alter only a common reserved set. -/
theorem sparse_boundary (F : Table) (hf : Doubles F) (m : Nat) :
    Doubles (positive F m) ∧ Doubles (collapse F m 0) ∧
    Agrees m F (positive F m) ∧ Agrees m F (collapse F m 0) ∧
    ExistsOWF (positive F m) ∧ ¬ExistsOWF (collapse F m 0) ∧
    Sparse m F (positive F m) ∧ Sparse m F (collapse F m 0) ∧
    ∀ n : Nat, ((words n).filter
      (fun w => decide (positive F m w ≠ collapse F m 0 w))).length ≤ 2^(n/3) := by
  have hp : Sparse m F (positive F m) := plant_sparse _ _ _
  have hc := collapse_sparse F m 0
  have he : Sparse m (positive F m) (collapse F m 0) :=
    fun w hw => (hp w hw).symm.trans (hc w hw)
  exact ⟨plant_doubles hf _ _,collapse_doubles hf _ _,hp.agree,hc.agree,
    positive_exists F m,negative F m 0,hp,hc,he.bound⟩

theorem positive_dense : Dense ExistsOWF := by
  intro F hf m
  obtain ⟨G,hG,hs,he⟩ := positive_sparse F hf m
  exact ⟨G,hG,hs.agree,he⟩

theorem negative_dense : Dense (fun G => ¬ExistsOWF G) := by
  intro F hf m
  obtain ⟨G,hG,hs,he⟩ := regular_dense F hf m
  exact ⟨G,hG,hs,regular_excludes he⟩

/-- No countable list of dense open requirements can force relative one-wayness. -/
theorem no_dense_requirements (P : Nat → Table → Prop)
    (ho : ∀ i, IsOpen (P i)) (hd : ∀ i, Dense (P i)) :
    Dense (fun G => (∀ i, P i G) ∧ ¬ExistsOWF G) := by
  let Q := fun j : Nat => if j%2=0 then P (j/2)
    else Band (unpack (j/2)).1 (unpack (j/2)).2
  have hqo (j) : IsOpen (Q j) := by
    unfold Q
    split
    · apply ho
    · apply band_open
  have hqd (j) : Dense (Q j) := by
    unfold Q
    split
    · apply hd
    · apply band_dense
  intro F hf m
  obtain ⟨G,hG,hs,he⟩ := baire Q hqo hqd F hf m
  refine ⟨G,hG,hs,fun i => ?_,regular_excludes (fun q M => ?_)⟩
  · simpa only [Q,show (2*i)%2=0 by omega,if_true,show (2*i)/2=i by omega]
      using he (2*i)
  · let i := pack q M
    simpa only [Q,show (2*i+1)%2≠0 by omega,if_false,show (2*i+1)/2=i by omega,
      i,unpack_pack] using he (2*i+1)

end OWF.Rel
