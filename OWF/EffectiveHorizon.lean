import OWF.EffectiveCost
import OWF.RelModel

namespace OWF.Effective
open Oracle

/-! A uniform, finite query horizon for each initial collection of tests.
All possible answers of the designated length are explored, without using
the table whose cost is being measured. -/

private def peak {α : Type} (xs : List α) (f : α → Nat) :=
  xs.foldr (fun x k => max (f x) k) 0

private theorem le_peak {α : Type} {xs : List α} (f : α → Nat) {x : α} (hx : x ∈ xs) :
    f x ≤ peak xs f := by
  unfold peak
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

/-- A strict bound on query lengths. At each internal node we test all
    possible answers of twice the length of the query. -/
private def span {q : Nat} (t : Tree q) : Nat :=
  match t with
  | .leaf _ _ => 0
  | .ask z k => max (z.length+1)
      (peak (words (z.length+z.length)) (fun y => span (k y)))

private theorem run_eq {q : Nat} (t : Tree q) {F G : Table} (hf : Rel.Doubles F)
    (h : Agrees (span t) F G) : run t F = run t G := by
  induction t with
  | leaf => rfl
  | ask z k ih =>
    rw [span] at h
    have hz := h z (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _))
    rw [run,run,← hz]
    apply ih (F z)
    intro x hx
    have hb := le_peak (fun y => span (k y)) (mem_words.mpr (hf z))
    exact h x (Nat.lt_of_lt_of_le hx (Nat.le_trans hb (Nat.le_max_right _ _)))

private def testDepth (A : Strategy) (n : Nat) :=
  peak (words (A.tapes n)) (fun r =>
    peak (words (n+n)) (fun y => span (A.tree n r y)))

private theorem count_eq (A : Strategy) (n : Nat) {F G : Table} (hf : Rel.Doubles F)
    (h : Agrees (max (n+1) (testDepth A n)) F G) : count A n F = count A n G := by
  unfold count
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  unfold payoff
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have same (z : Bits) (hz : z.length = n) : F z = G z :=
    h z (Nat.lt_of_lt_of_le (by omega : z.length < n+1) (Nat.le_max_left _ _))
  have hx' := mem_words.mp hx
  have hy : F x ∈ words (n+n) := mem_words.mpr (by rw [hf, hx'])
  have hb : span (A.tree n r (F x)) ≤ testDepth A n :=
    Nat.le_trans (le_peak (fun y => span (A.tree n r y)) hy)
      (le_peak (fun s => peak (words (n+n)) (fun y => span (A.tree n s y))) hr)
  have hr' := run_eq (A.tree n r (F x)) hf (G := G)
    (fun z hz => h z (Nat.lt_of_lt_of_le hz (Nat.le_trans hb (Nat.le_max_right _ _))))
  simp only [reward, ← same x hx', hr']
  by_cases hz : (run (A.tree n r (F x)) G).length = n
  · rw [same _ hz]
  · simp [hz]

/-- A bound on the lengths read by tests below n, including the original
    inputs and any correct-length guesses. -/
def depth (E : Nat → Strategy) : Nat → Nat
  | 0 => 0
  | n+1 => max (depth E n) (max (n+1) (peak (List.range n) (fun i => testDepth (E i) n)))

theorem depth_mono (E : Nat → Strategy) (n : Nat) : depth E n ≤ depth E (n+1) := by
  rw [depth]
  exact Nat.le_max_left _ _

theorem depth_ge (E : Nat → Strategy) (n : Nat) : n ≤ depth E n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [depth]
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

/-- The second table can be arbitrary outside the finite horizon, so in
    particular it may be a finite truncation of the first. -/
theorem stable_left (E : Nat → Strategy) (n : Nat) {F G : Table}
    (hf : Rel.Doubles F) (h : Agrees (depth E n) F G) :
    total E n F = total E n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ha : Agrees (depth E n) F G :=
      fun x hx => h x (Nat.lt_of_lt_of_le hx (depth_mono E n))
    rw [total, total, ih ha]
    apply congrArg (Nat.add _)
    unfold cost
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hb : max (n+1) (testDepth (E i) n) ≤ depth E (n+1) := by
      rw [depth]
      have := le_peak (fun j => testDepth (E j) n) hi
      exact Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans this (Nat.le_max_right _ _)⟩) (Nat.le_max_right _ _)
    have he := count_eq (E i) n hf (G := G) (fun x hx => h x (Nat.lt_of_lt_of_le hx hb))
    simp only [bad, he]

theorem stable (E : Nat → Strategy) (n : Nat) {F G : Table}
    (hf : Rel.Doubles F) (_hg : Rel.Doubles G) (h : Agrees (depth E n) F G) :
    total E n F = total E n G := by
  exact stable_left E n hf h

end OWF.Effective
