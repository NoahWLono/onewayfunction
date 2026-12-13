import OWF.DecisionMargin
import OWF.DecisionRegret

namespace OWF.DecisionGame

open BitGame

private theorem times_left (ys : List Bits) (f : Bits → Nat) (c : Nat) :
    c * (ys.map f).sum = (ys.map (fun x => c*f x)).sum := by
  induction ys <;> simp [*,Nat.mul_add]

private theorem times_right (ys : List Bits) (f : Bits → Nat) (c : Nat) :
    (ys.map f).sum * c = (ys.map (fun x => f x*c)).sum := by
  induction ys <;> simp [*,Nat.add_mul]

private theorem sizes (g : Bits → Bits) (n : Nat) :
    ((support g n).map (fun y => (IL.fiber g n y).length)).sum = 2^n := by
  have h := by_fiber g n (fun _ => 1)
  simpa only [W_const,IL.total,List.map_const',List.sum_replicate_nat,Nat.mul_one] using h.symm

private theorem from_regret (g : Bits → Bits) (label : Bits → Bool)
    (A : Bits → Bits → Bool) (n b D : Nat)
    (hm : ∀ y, let xs := IL.fiber g n y
      D * discrepancy g label n (n+b) (fraction A n) y * 2^n ≤
        xs.length * 2^(n+b) * 2^n + 4*D^2 *
          W n (fun t => W b (fun r =>
            wrong xs.length (IL.count xs label) (2^n) (rank t) (A (joinB y t) r)))) :
    D * bias g label n (n+b) (fraction A n) * 2^n ≤
      2^n * 2^(n+b) * 2^n + 4*D^2 * regret g label n b A := by
  have he := congrArg (fun z => z * 2^(n+b) * 2^n) (sizes g n)
  dsimp only at he
  rw [← he, bias,regret,times_left,times_right,times_right,times_right,
    times_left,← sum_map_add]
  exact sum_map_mono _ (fun y _ => hm y)

private theorem pay {n b N v r : Nat} (hn : 4 ≤ n) (hlo : n^2 ≤ N)
    (hm : n^5 * v * 2^n ≤ 2^n * 2^(n+b) * 2^n + 4*(n^5)^2 * r)
    (hr : N^6 * r ≤ 2 * 2^n * 2^n * 2^n * 2^b) :
    n^4 * v ≤ 2^n * 2^(n+b) := by
  have hc : 2 * (4*(n^5)^2) ≤ N^6 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_left hlo 6)
    rw [← Nat.mul_assoc 2 4, ← Nat.pow_mul,← Nat.pow_mul,show 2*6 = 2+5*2 by decide,
      Nat.pow_add n 2]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (show 2*4 ≤ 4^2 by decide) (Nat.pow_le_pow_left hn _))
  have hu : 4*(n^5)^2*r ≤ 2^n * 2^(n+b) * 2^n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hc)
    apply Nat.le_trans hr
    exact Nat.le_of_eq (by rw [Nat.pow_add]; ac_rfl)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := n))
  rw [← Nat.mul_assoc 2 (n^4)]
  have hl : 2*n^4 ≤ n^5 := by
    rw [Nat.pow_succ n 4, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))
  rw [Nat.mul_assoc 2]
  omega

/-- A rule that nearly matches the optimal accuracy on random thresholds
    can simulate the original bit by drawing a threshold and using the
    rule's answer directly. -/
theorem calibrate {g : Bits → Bits} {label : Bits → Bool}
    {n N b : Nat} {A : Bits → Bits → Bool} (hn : 4 ≤ n) (hlo : n^2 ≤ N)
    (hhi : N < (n+1)^2) (ht : 8*n^5 ≤ 2^n)
    (hc : competitive (feature g) (target label) N b A (N^6)) :
    close g label n (n+b) (fraction A n) (n^4) := by
  apply (close_iff_bias _ _ _ _ _ _).mpr
  have hreg := regret_bound g label n N b _ A hn hlo hhi hc
  refine pay hn hlo (from_regret g label A n b (n^5) ?_) hreg
  intro y
  let xs := IL.fiber g n y
  exact margin n b (n^5) xs.length (IL.count xs label) (fun t => A (joinB y t))
    (List.length_filter_le _ _) (Nat.pow_pos (by omega)) ht

end OWF.DecisionGame
