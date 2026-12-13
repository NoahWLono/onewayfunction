import OWF.RelModel

namespace OWF.Rel
open Oracle

/-- Density among length-doubling tables, using strict length cutoffs. -/
def Dense (P : Table → Prop) : Prop :=
  ∀ F : Table, Doubles F → ∀ m : Nat, ∃ G : Table, Doubles G ∧ Agrees m F G ∧ P G

/-- Membership of a length-doubling table is witnessed by a finite prefix. -/
def IsOpen (P : Table → Prop) : Prop :=
  ∀ F : Table, Doubles F → P F → ∃ m, ∀ G : Table, Doubles G → Agrees m F G → P G

private structure Stage where
  center : Table
  valid : Doubles center
  cutoff : Nat

private theorem refine_stage {P : Table → Prop} (ho : IsOpen P) (hd : Dense P) (s : Stage) :
    ∃ t : Stage, s.cutoff < t.cutoff ∧ Agrees s.cutoff s.center t.center ∧
      ∀ G, Doubles G → Agrees t.cutoff t.center G → P G := by
  obtain ⟨F,hF,ha,hp⟩ := hd s.center s.valid s.cutoff
  obtain ⟨m,hm⟩ := ho F hF hp
  refine ⟨⟨F,hF,max (s.cutoff+1) m⟩,?_,ha,fun G hG h => hm G hG ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  · exact fun x hx => h x (Nat.lt_of_lt_of_le hx (Nat.le_max_right _ _))

/-- From any finite prefix choose successive refinements, each witnessing
one more open requirement. Increasing cutoffs freeze every bit of the
limiting table at some finite stage. -/
theorem baire (P : Nat → Table → Prop) (ho : ∀ i, IsOpen (P i)) (hd : ∀ i, Dense (P i)) :
    Dense (fun F => ∀ i, P i F) := by
  intro F hF m
  let start : Stage := ⟨F,hF,m⟩
  let advance (i : Nat) (s : Stage) := Classical.choose (refine_stage (ho i) (hd i) s)
  let chain : Nat → Stage := Nat.rec (motive := fun _ => Stage) start advance
  have step (i : Nat) :
      (chain i).cutoff < (chain (i+1)).cutoff ∧
      Agrees (chain i).cutoff (chain i).center (chain (i+1)).center ∧
      ∀ G, Doubles G → Agrees (chain (i+1)).cutoff (chain (i+1)).center G → P i G :=
    Classical.choose_spec (refine_stage (ho i) (hd i) (chain i))
  have grows (i : Nat) : i ≤ (chain i).cutoff := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (step i).1
  have stable (i j : Nat) (hij : i ≤ j) :
      (chain i).cutoff ≤ (chain j).cutoff ∧
      Agrees (chain i).cutoff (chain i).center (chain j).center := by
    induction hij with
    | refl => exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
    | @step j _ ih =>
      exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt (step j).1),fun x hx =>
        (ih.2 x hx).trans ((step j).2.1 x (Nat.lt_of_lt_of_le hx ih.1))⟩
  let G : Table := fun x => (chain (x.length+1)).center x
  have hG : Doubles G := fun x => (chain (x.length+1)).valid x
  have frozen (i : Nat) : Agrees (chain i).cutoff (chain i).center G := by
    intro x hx
    rcases Nat.le_total i (x.length+1) with hi | hi
    · exact (stable i _ hi).2 x hx
    · exact ((stable _ _ hi).2 x (grows (x.length+1))).symm
  have h0 : chain 0 = start := by rfl
  have hprefix := frozen 0
  rw [h0] at hprefix
  exact ⟨G,hG,hprefix,fun i => (step i).2.2 G hG (frozen (i+1))⟩

end OWF.Rel
