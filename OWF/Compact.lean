import OWF.Resample

namespace OWF.Oracle

/-- Agreement up to a strict length cutoff. -/
def Agrees (m : Nat) (F G : Table) : Prop :=
  ∀ x : Bits, x.length < m → F x = G x

/-- A prefix occurring arbitrarily far along the sequence. -/
private def Recurs (S : Nat → Table) (m : Nat) (F : Table) : Prop :=
  ∀ N, ∃ j, N ≤ j ∧ Agrees m F (S j)

/-- Infinite pigeonhole for a finite list of alternatives. -/
private theorem pigeon {α : Type} (xs : List α) (P : α → Nat → Prop)
    (h : ∀ N : Nat, ∃ j, N ≤ j ∧ ∃ x ∈ xs, P x j) :
    ∃ x ∈ xs, ∀ N : Nat, ∃ j, N ≤ j ∧ P x j := by
  induction xs with
  | nil =>
    obtain ⟨_, _, _, hx, _⟩ := h 0
    contradiction
  | cons a xs ih =>
    by_cases ha : ∀ N : Nat, ∃ j, N ≤ j ∧ P a j
    · exact ⟨a, List.mem_cons_self, ha⟩
    obtain ⟨k, hk⟩ := Classical.not_forall.mp ha
    have h' : ∀ N : Nat, ∃ j, N ≤ j ∧ ∃ x ∈ xs, P x j := by
      intro N
      obtain ⟨j, hj, x, hx, hp⟩ := h (max N k)
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact False.elim (hk ⟨j, by omega, hp⟩)
      · exact ⟨j, by omega, x, hmem, hp⟩
    obtain ⟨x, hx, hr⟩ := ih h'
    exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

/-- At length m there are finitely many possible whole slices, namely
    the members of tables m. Extend a recurring prefix by one such slice. -/
private theorem extend_recurs (S : Nat → Table)
    (h : ∀ m, ∀ x : Bits, x.length < m → (S m x).length = x.length + x.length)
    (m : Nat) (F : Table) (hf : Recurs S m F) :
    ∃ G, Recurs S (m+1) G ∧ Agrees m F G := by
  let extend (T : Table) : Table := fun x => if x.length = m then T x else F x
  obtain ⟨T, _, hr⟩ := pigeon (tables m) (fun T j => Agrees (m+1) (extend T) (S j)) (by
    intro N
    obtain ⟨j, hj, ha⟩ := hf (max N (m+1))
    let T : Table := fun x => if x.length = m then S j x else []
    refine ⟨j, by omega, T, mem_tables.mpr ?_, ?_⟩
    · intro x
      by_cases hx : x.length = m
      · simpa [T, hx] using h j x (by omega)
      · simp [T, hx]
    · intro x hx
      by_cases he : x.length = m
      · simp [extend, T, he]
      · simp [extend, he, ha x (by omega)])
  exact ⟨extend T, hr, by intro x hx; simp [extend, Nat.ne_of_lt hx]⟩

/-- A length-doubling sequence of partial oracle tables has a total
    cluster point in the topology of finite-length agreement. -/
theorem compact (S : Nat → Table)
    (h : ∀ m, ∀ x : Bits, x.length < m → (S m x).length = x.length + x.length) :
    ∃ F : Table, (∀ x, (F x).length = x.length + x.length) ∧
      ∀ m N : Nat, ∃ j, N ≤ j ∧ Agrees m F (S j) := by
  let prefixAt (m : Nat) := {F : Table // Recurs S m F}
  let start : prefixAt 0 := ⟨fun _ => [], fun N => ⟨N, Nat.le_refl _, by intro _; omega⟩⟩
  let next (m : Nat) (F : prefixAt m) : prefixAt (m+1) :=
    ⟨Classical.choose (extend_recurs S h m F.val F.property),
      (Classical.choose_spec (extend_recurs S h m F.val F.property)).1⟩
  let chain : (m : Nat) → prefixAt m := Nat.rec (motive := prefixAt) start next
  have hchain (m : Nat) : chain (m+1) = next m (chain m) := by rfl
  have step (m : Nat) : Agrees m (chain m).val (chain (m+1)).val := by
    rw [hchain]
    exact
      (Classical.choose_spec (extend_recurs S h m (chain m).val (chain m).property)).2
  let F : Table := fun x => (chain (x.length + 1)).val x
  have consistent (m : Nat) : Agrees m F (chain m).val := by
    induction m with
    | zero => intro _; omega
    | succ m ih =>
      intro x hx
      by_cases he : x.length = m
      · unfold F; rw [he]
      · exact (ih x (by omega)).trans (step m x (by omega))
  refine ⟨F, ?_, ?_⟩
  · intro x
    obtain ⟨j, hj, ha⟩ := (chain (x.length+1)).property (x.length+1)
    unfold F
    rw [ha x (by omega)]
    exact h j x (by omega)
  · intro m N
    obtain ⟨j, hj, ha⟩ := (chain m).property N
    exact ⟨j, hj, fun x hx => (consistent m x hx).trans (ha x hx)⟩

end OWF.Oracle
