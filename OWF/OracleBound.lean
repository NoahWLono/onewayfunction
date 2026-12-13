import OWF.Tree
import OWF.Diagonal

namespace OWF.Oracle

/-- The inverter knows the output, has adaptive access to the same table,
    and wins with any n-bit preimage, including a collision. -/
def reward {q : Nat} (A : Bits → Tree q) (F : Table) (n : Nat) (x : Bits) : Nat :=
  let z := run (A (F x)) F
  if z.length = n ∧ F z = F x then 1 else 0

def payoff {q : Nat} (A : Bits → Tree q) (n : Nat) (F : Table) : Nat :=
  ((words n).map (reward A F n)).sum

def touch {q : Nat} (t : Tree q) (F : Table) (y x : Bits) : Nat :=
  if run t (patch F x y) ≠ run t F ∨ run t F = x then 1 else 0

def other {q : Nat} (A : Bits → Tree q) (F : Table) (n : Nat) (y : Bits) : Nat :=
  if (run (A y) F).length = n ∧ F (run (A y) F) = y then 1 else 0

theorem split_reward {q : Nat} (A : Bits → Tree q) (F : Table) (n : Nat) (y x : Bits) :
    reward A (patch F x y) n x ≤ touch (A y) F y x + other A F n y := by
  unfold reward touch other
  have h : patch F x y x = y := by simp [patch]
  simp only [h]
  by_cases ht : run (A y) (patch F x y) ≠ run (A y) F ∨ run (A y) F = x
  · rw [if_pos ht]; split <;> omega
  · obtain ⟨he,hn⟩ := not_or.mp ht
    rw [if_neg ht, Nat.zero_add, Classical.not_not.mp he]
    simp [patch,hn]

private theorem sum_touch {q : Nat} (t : Tree q) (F : Table) (n : Nat) (y : Bits) :
    ((words n).map (touch t F y)).sum ≤ q+1 := by
  simpa only [touch, decide_eq_true_eq, sum_map_indicator] using
    (show ((words n).map (fun x => if decide (run t (patch F x y) ≠ run t F ∨
      run t F = x) then 1 else 0)).sum ≤ q+1 by
        rw [sum_map_indicator]; exact query_bound t F y n)

private theorem sum_other {q : Nat} (A : Bits → Tree q) (F : Table) (n : Nat) :
    ((words (n+n)).map (other A F n)).sum ≤ 2^n := by
  have h := range_bound n (n+n) F (fun y => run (A y) F)
  rw [← sum_map_indicator] at h
  simpa only [other, decide_eq_true_eq] using h

theorem patched_bound {q : Nat} (A : Bits → Tree q) (F : Table) (n : Nat) :
    ((words n).map (fun x => ((words (n+n)).map
      (fun y => reward A (patch F x y) n x)).sum)).sum ≤ 2^(n+n) * (q+2) := by
  rw [sum_map_comm (words n) (words (n+n)) (fun x y => reward A (patch F x y) n x)]
  have h (y : Bits) : ((words n).map (fun x => reward A (patch F x y) n x)).sum ≤
      (q+1) + 2^n * other A F n y := by
    apply Nat.le_trans (sum_map_mono (words n) (fun x _ => split_reward A F n y x))
    rw [sum_map_add, List.map_const', List.sum_replicate_nat, words_length]
    exact Nat.add_le_add_right (sum_touch (A y) F n y) _
  apply Nat.le_trans (sum_map_mono (words (n+n)) (fun y _ => h y))
  rw [sum_map_add, Diagonal.mul_sum _ (other A F n), List.map_const',
    List.sum_replicate_nat, words_length, Nat.mul_succ _ (q+1)]
  exact Nat.add_le_add_left (by rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ (sum_other A F n)) _

theorem resampling_bound {q : Nat} (A : Bits → Tree q) (n : Nat) (fs : List Table)
    (hs : ∀ x : Bits, x.length = n → ∀ p : Table → Nat,
      (fs.map (fun F => ((words (n+n)).map (fun y => p (patch F x y))).sum)).sum =
      2 ^ (n+n) * (fs.map p).sum) :
    (fs.map (payoff A n)).sum ≤ fs.length * (q+2) := by
  apply Nat.le_of_mul_le_mul_left (c := 2^(n+n)) _ (Nat.pow_pos (by decide))
  unfold payoff
  rw [sum_map_comm fs (words n) (fun F x => reward A F n x),
    ← Diagonal.mul_sum, Nat.mul_left_comm]
  let p := fun F x => ((words (n+n)).map (fun y => reward A (patch F x y) n x)).sum
  have he (x : Bits) (hx : x ∈ words n) : 2^(n+n) *
      (fs.map (fun F => reward A F n x)).sum =
      (fs.map (fun F => p F x)).sum :=
    (hs x (mem_words.mp hx) (fun F => reward A F n x)).symm
  rw [List.map_congr_left he, sum_map_comm (words n) fs (fun x F => p F x)]
  exact sum_map_le_length_mul _ _ _ (fun F _ => patched_bound A F n)

theorem table_bound {q : Nat} (A : Bits → Tree q) (n : Nat) :
    ((tables n).map (payoff A n)).sum ≤ (tables n).length * (q+2) :=
  resampling_bound A n _ (resample n)

/-- A fixed strategy for all lengths. Each tape and challenge selects
    an adaptive query tree. Computation between probes is unrestricted. -/
structure Strategy where
  exponent : Nat
  tapes : Nat → Nat
  tree : (n : Nat) → Bits → Bits → Tree ((n+2)^exponent)

def count (a : Strategy) (n : Nat) (F : Table) :=
  ((words (a.tapes n)).map fun r => payoff (a.tree n r) n F).sum

def meanBound (a : Strategy) (n : Nat) :=
  2 ^ (a.tapes n) * ((n+2)^a.exponent + 2)

def loss (n : Nat) := n * (n+1) * (n+2)

def Hard (F : Table) (a : Strategy) : Prop :=
  ∀ d : Nat, ∃ N, ∀ n : Nat, N ≤ n → n ^ d * count a n F < 2^(a.tapes n) * 2^n

private theorem polynomial (n k : Nat) (hn : 1 ≤ n) :
    loss n * ((n+2)^k + 2) ≤ (81 * 3^k) * n^(3+k) := by
  have h1 : loss n ≤ (3*n)^3 := by
    unfold loss
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have h2 : (n+2)^k + 2 ≤ 3 * (3*n)^k := by
    have := Nat.pow_le_pow_left (by omega : n+2 ≤ 3*n) k
    have := Nat.pow_pos (n := k) (by omega : 0 < 3*n)
    omega
  apply Nat.le_trans (Nat.mul_le_mul h1 h2)
  rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_add, ← Nat.mul_assoc 3 (3^k),
    Nat.mul_mul_mul_comm (3^3), ← Nat.mul_assoc (3^3)]
  exact Nat.le_refl _

theorem hard_of_count {a : Strategy} {F : Table} {i : Nat}
    (h : ∀ n, i < n → count a n F ≤ loss n * meanBound a n) : Hard F a := by
  intro d
  obtain ⟨N,hN⟩ := exp_dominates_mul (81 * 3^a.exponent) (d+(3+a.exponent))
  refine ⟨max N (i+1), fun n hn => ?_⟩
  have he := hN n (by omega)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (h n (by omega)))
  unfold meanBound
  rw [Nat.mul_left_comm (loss n), Nat.mul_left_comm (n^d)]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (polynomial n a.exponent (by omega)))
  rw [Nat.mul_left_comm, ← Nat.pow_add]
  exact he

end OWF.Oracle
