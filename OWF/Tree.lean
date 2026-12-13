import OWF.Resample

namespace OWF.Oracle

/-- Adaptive oracle algorithms with at most q queries. The leaf can output
    an arbitrary guess even when the remaining query budget is positive. -/
inductive Tree : Nat → Type
  | leaf (q : Nat) (z : Bits) : Tree q
  | ask {q : Nat} (z : Bits) (k : Bits → Tree q) : Tree (q+1)

def run {q : Nat} (t : Tree q) (F : Table) : Bits :=
  match t with
  | .leaf _ z => z
  | .ask z k => run (k (F z)) F

/-- List of queries on the original table followed by the final guess.
    Repeated queries are allowed. -/
def path {q : Nat} (t : Tree q) (F : Table) : List Bits :=
  match t with
  | .leaf _ z => [z]
  | .ask z k => z :: path (k (F z)) F

theorem path_length {q : Nat} (t : Tree q) (F : Table) :
    (path t F).length ≤ q+1 := by
  induction t with
  | leaf q z => simp [path]
  | ask z k ih => simpa [path] using ih (F z)

/-- Changing an entry outside this path cannot affect the output. -/
theorem outside_path {q : Nat} (t : Tree q) (F : Table) (x y : Bits)
    (h : x ∉ path t F) : run t (patch F x y) = run t F ∧ run t F ≠ x := by
  induction t with
  | leaf q z =>
    simp only [path, List.mem_singleton] at h
    exact ⟨rfl, Ne.symm h⟩
  | ask z k ih =>
    simp only [path, List.mem_cons, not_or] at h
    have hz : patch F x y z = F z := if_neg (Ne.symm h.1)
    rw [run, hz, run]
    exact ih (F z) h.2

/-- Across possible hidden inputs, at most q+1 can affect the tree's
    response or equal its original guess. The tree may depend on y. -/
theorem query_bound {q : Nat} (t : Tree q) (F : Table) (y : Bits) (n : Nat) :
    ((words n).filter (fun x => decide (run t (patch F x y) ≠ run t F ∨ run t F = x))).length
      ≤ q+1 := by
  refine Nat.le_trans ?_ (path_length t F)
  apply nodup_length_le_of_subset ((words_nodup n).sublist List.filter_sublist)
  intro x hx
  by_cases h : x ∈ path t F
  · exact h
  · obtain ⟨ho,hg⟩ := outside_path t F x y h
    exact False.elim ((of_decide_eq_true (List.mem_filter.mp hx).2).elim
      (fun hn => hn ho) hg)

/-- An XOR shift, although hard to predict without its mask or oracle
    access, is inverted by a single forward query on the challenge. -/
def queryOnce (y : Bits) : Tree 1 := .ask y (fun z => .leaf 0 z)

theorem invert_mask (s x : Bits) : run (queryOnce (mask s x)) (mask s) = x := by
  exact mask_mask s x

end OWF.Oracle
