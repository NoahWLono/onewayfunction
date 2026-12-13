import OWF.OraclePredict
import OWF.ILSampler

namespace OWF.IL

private theorem split_agreement (f g : Bits → Bits) (A : Attack) (k n D : Nat) :
    ∃ P : Event, D * sampled g A k n P ≤ trials k n ∧
    D * (Oracle.matchesAt f g n * 2^(coins k n)) ≤
    D * (real g n P * 2^(coins k n)) + D^2 * successes f A k n := by
  let R := 2^(coins k n)
  let w := fun y => hits (coins k n) (fun r => A (unary n,y,r)) (verifies f n y)
  let P : Event := fun y x => decide (D * w y < R) && verifies f n y x
  refine ⟨P,?_,?_⟩
  · rw [sampled,W,← Diagonal.mul_sum,trials,Nat.mul_comm R,← words_length n]
    apply sum_map_le_length_mul
    intro x _
    by_cases h : D * w (g x) < R
    · simp only [P,decide_eq_true h,Bool.true_and]
      exact Nat.le_of_lt h
    · simp [P,h,hits,count,List.filter_eq_nil_iff.mpr (show ∀ r ∈ words (coins k n), (fun _ => false) r ≠ true by simp)]
  · let a (x : Bits) : Nat := if f x = g x then 1 else 0
    let b (x : Bits) : Nat := if P (g x) x then 1 else 0
    have hb : D * R * W n a ≤ D * R * W n b + D^2 * W n (fun x => w (f x)) := by
      unfold W
      rw [← Diagonal.mul_sum,← Diagonal.mul_sum,← Diagonal.mul_sum,← sum_map_add]
      apply sum_map_mono
      intro x hx
      by_cases h : f x = g x
      · have he := mem_words.mp hx
        by_cases ht : D * w (g x) < R
        · simp [a,b,P,h,ht,verifies,he]
        · have hi := Nat.mul_le_mul_left D (Nat.le_of_not_gt ht)
          rw [← Nat.mul_assoc,← Nat.pow_two] at hi
          simpa [a,b,P,h,ht] using hi
      · simp [a,h]
    rw [← sampled_verifies, Nat.mul_comm (Oracle.matchesAt f g n), Nat.mul_comm (real g n P),
      ← Nat.mul_assoc, ← Nat.mul_assoc D (2^(coins k n)) (real g n P)]
    exact hb

theorem close_agreement (f g : Bits → Bits) (A : Attack) (k n d : Nat) (hn : 3 ≤ n)
    (hc : Close g A k n (d+1))
    (hs : n^((d+1)*2) * successes f A k n < trials k n) :
    n^d * Oracle.matchesAt f g n < 2^n := by
  obtain ⟨P,hP,h⟩ := split_agreement f g A k n (n^(d+1))
  have hi := close_symm hc P
  rw [Nat.pow_mul] at hs
  have hlt : n^(d+1) * (Oracle.matchesAt f g n * 2^(coins k n)) < 3 * trials k n := by omega
  have ht := Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ hn)
  rw [Nat.pow_succ, trials] at ht
  have eq : n^d * n * (Oracle.matchesAt f g n * 2^(coins k n)) =
      n * (2^(coins k n) * (n^d * Oracle.matchesAt f g n)) := by ac_rfl
  rw [eq] at ht
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left ht)

theorem agreement_bands {f g : Bits → Bits} (hs : Secure f) (hg : Poly g)
    (h : ¬ExistsOWF) (d q : Nat) (hq : 1 ≤ q) :
    ∀ M : Nat, ∃ m : Nat, M ≤ m ∧ ∀ n : Nat, m ≤ n → n ≤ m^q →
      n^d * Oracle.matchesAt f g n < 2^n := by
  obtain ⟨A,ha,k,hc⟩ := sampling_bands hg h (d+1) q hq
  obtain ⟨N,hN⟩ := hs A ha k ((d+1)*2)
  intro M
  obtain ⟨m,hm,he⟩ := hc (max 3 (max M N))
  exact ⟨m,by omega,fun n hn hq' => close_agreement f g A k n d (by omega)
    (he n hn hq') (hN n (by omega))⟩

/-- The secure map need not be an efficient function. Its efficient
approximation only needs an inverse-polynomial overlap at one length
in every sufficiently late interval. -/
theorem of_agreement {f g : Bits → Bits} (hs : Secure f) (hg : Poly g)
    {d q : Nat} (hq : 1 ≤ q) (h : ∃ M, ∀ m : Nat, M ≤ m → ∃ n : Nat,
       m ≤ n ∧ n ≤ m^q ∧ 2^n ≤ n^d * Oracle.matchesAt f g n) : ExistsOWF := by
  obtain ⟨M,hM⟩ := h
  apply Classical.byContradiction
  intro hno
  obtain ⟨m,hm,hu⟩ := agreement_bands hs hg hno d q hq M
  obtain ⟨n,hn,hn',he⟩ := hM m hm
  exact Nat.not_le_of_gt (hu n hn hn') he

end OWF.IL
