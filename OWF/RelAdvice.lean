import OWF.RelPositive

namespace OWF.Rel
open Oracle

private theorem overhead (n b : Nat) (hn : 385 ≤ n) (hb : b ≤ n) :
    12 * loss n * (b+1)^2 < n^6 := by
  calc
    _ ≤ 12 * ((2*n)*(2*n)*(2*n)) * (2*n)^2 := by
      unfold loss
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul (by omega) (by omega)) (by omega))) (Nat.pow_le_pow_left (by omega) _)
    _ = 384 * n^5 := by
      rw [Nat.mul_pow,show (384:Nat) = 12*2*2*2*2^2 by decide,show (5:Nat) = 3+2 by decide,
        Nat.pow_add n,show n^3 = n*n*n by rw [Nat.pow_succ,Nat.pow_two]]
      ac_rfl
    _ < _ := by
      rw [Nat.pow_succ n 5,Nat.mul_comm 384]
      exact Nat.mul_lt_mul_of_pos_left hn (Nat.pow_pos (by omega))

/-- Even when the evaluator sees the original oracle, a logarithmic
advice deficit (depending on d) forces agreement probability below n^(-d). -/
theorem advice_gap (F : Table) (m : Nat) {g : Table} (hg : Efficient F g) :
    ∃ N, ∀ n : Nat, N ≤ n → ∀ (a : Bits) (d : Nat),
      n^(2*d+6) * 2^a.length ≤ 2^n →
      n^d * matchesAt (hidden F m) (fun x => g (joinB a x)) n < 2^n := by
  obtain ⟨N,hN⟩ := hidden_agreement F m hg
  refine ⟨max N 385,fun n hn a d ha => ?_⟩
  have hn' : 385 ≤ n := by omega
  have ht : 2^a.length ≤ 2^n :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))) ha
  have hlen : a.length ≤ n := by
    apply Nat.le_of_not_gt
    intro h
    have hi := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [Nat.pow_succ] at hi
    have : 0 < 2^n := Nat.pow_pos (by decide)
    omega
  let K := matchesAt (hidden F m) (fun x => g (joinB a x)) n
  suffices h : (n^d*K)^2 < (2^n)^2 from Nat.lt_of_not_ge (fun h' =>
    Nat.not_le_of_gt h (Nat.pow_le_pow_left h' _))
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm d 2,Nat.pow_two (2^n)]
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (hN n (by omega) a hlen)
    _ < n^(2*d) * (n^6 * 2^(a.length+n)) :=
      Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right (overhead n a.length hn' hlen)
          (Nat.pow_pos (by decide))) (Nat.pow_pos (by omega))
    _ = n^(2*d+6) * 2^a.length * 2^n := by
      rw [Nat.pow_add n, Nat.pow_add 2 a.length]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ ha

theorem plain_advice_gap (F : Table) (m : Nat) {g : Bits × Bits → Bits} (hg : Poly g) :
    ∃ N, ∀ n : Nat, N ≤ n → ∀ (a : Bits) (d : Nat),
      n^(2*d+6) * 2^a.length ≤ 2^n →
      n^d * matchesAt (hidden F m) (fun x => g (a,x)) n < 2^n := by
  simpa only [fstB_joinB,sndB_joinB] using
    advice_gap F m (include_poly F (hg.comp (poly_fstB.pair poly_sndB)))

end OWF.Rel
