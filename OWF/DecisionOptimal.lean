import OWF.DecisionEquiv
import OWF.DecisionEasy

namespace OWF.DecisionGame

/-- When the true bit is known, predicting it is optimal at every threshold.
The competitor can tie when the independent comparison is deterministic. -/
private theorem unit_optimal (a j : Nat) (hj : j ≤ a) (u v : Bool) :
    unitPay a j u v ≤ unitPay a j u u := by
  cases u <;> cases v <;> simp [unitPay] <;> omega

/-- Exact recovery of the inner bit gives an optimal classifier for the
outer experiment. The learner can ignore the threshold altogether. -/
theorem deterministic_optimal {g : Bits → Bits} {label D : Bits → Bool}
    (hd : ∀ z, D (g z) = label z) (n N : Nat) (hn : 4 ≤ n)
    (hlo : n^2 ≤ N) (hhi : N < (n+1)^2) (L : Bits → Bool) :
    score (feature g) (target label) N L ≤
      score (feature g) (target label) N (fun z => D (fstB z)) := by
  let d := N - (3*n+1)
  have he : N = n + (n + (n + (d+1))) := by
    rw [Nat.pow_two] at hlo
    have := Nat.mul_le_mul_left n hn
    unfold d
    omega
  unfold score
  rw [he,W_split,W_split]
  apply W_mono
  intro x hx
  rw [W_split,W_split]
  apply W_mono
  intro t ht
  rw [W_split,W_split,branch_score g label L n N d hlo hhi he x t hx ht,
    branch_score g label (fun z => D (fstB z)) n N d hlo hhi he x t hx ht,
    fstB_joinB,hd]
  have hj := rank_lt t
  rw [ht] at hj
  exact Nat.mul_le_mul_left _ (unit_optimal _ _ (Nat.le_of_lt hj) _ _)

/-- A single efficient classifier that attains optimum at every
sufficiently large length excludes every positive accuracy gap. -/
theorem excludes_hard {g : Bits → Bits} {label C : Bits → Bool} {M : Nat}
    (hp : Poly C) (ho : ∀ N : Nat, M ≤ N → ∀ L : Bits → Bool,
      score g label N L ≤ score g label N C) (d : Nat) : ¬Hard g label d := by
  intro h
  let A : Test := fun p => C p.2.1
  have ha : Poly A := hp.comp (Poly.fst.comp Poly.snd)
  obtain ⟨K,hK⟩ := h A ha 0
  let n := max M K
  have he : played g label n (coins 0 n) (fun y r => A (unary n,y,r)) =
      score g label n C * 2^(coins 0 n) := by
    rw [played,W_swap]
    change W (coins 0 n) (fun _ => score g label n C) = _
    rw [W_const,Nat.mul_comm]
  apply hK n (Nat.le_max_right _ _)
  intro L
  rw [he]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (ho n (Nat.le_max_left _ _) L))) (Nat.le_add_right _ _)

/-- In the difference-string control a single polynomial classifier
attains the optimum at every length N ≥ 16. -/
theorem diff_optimal :
    ∃ C : Bits → Bool, Poly C ∧ ∀ N : Nat, 16 ≤ N → ∀ L : Bits → Bool,
      score (exampleView diff) exampleLabel N L ≤ score (exampleView diff) exampleLabel N C := by
  obtain ⟨D,hD,hd⟩ := easy_secret
  refine ⟨fun z => D (fstB z),hD.comp poly_fstB,fun N hN L => ?_⟩
  obtain ⟨n,hn,hlo,hhi⟩ := Amp.cover 0 4 N hN
  exact deterministic_optimal hd n N hn hlo hhi L

theorem diff_not_hard (d : Nat) : ¬Hard (exampleView diff) exampleLabel d := by
  obtain ⟨_,hp,ho⟩ := diff_optimal
  exact excludes_hard hp ho d

end OWF.DecisionGame
