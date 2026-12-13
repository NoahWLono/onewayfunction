import OWF.Local
import OWF.Sharp
import OWF.Asymptotic

namespace OWF.Local

theorem optimum (n q : Nat) :
    (∀ a : Bits → Bits, (∀ i, Reads q (fun y => bit (a y) i)) →
      2 ^ blocks n q * ((words n).filter (fun x => decide (a (diff x) = x))).length ≤ 2 ^ n) ∧
    (∃ a : Bits → Bits, (∀ i, Reads q (fun y => bit (a y) i)) ∧
      2 ^ blocks n q * ((words n).filter (fun x => decide (a (diff x) = x))).length = 2 ^ n) :=
  ⟨fun _ ha => upper ha n, sharp n q⟩

/-- At most sqrt(n) probes per bit gives negligible inversion probability.
    Only an eventual bound is needed. -/
def RootLocal (A : Attack) (k : Nat) : Prop :=
  ∃ N, ∀ n : Nat, N ≤ n → ∃ q, q*q ≤ n ∧ LocalAt A k n q

theorem root_to_blocks (n q : Nat) (hq : q*q ≤ n) :
    n ≤ 9 * (blocks n q + 1) ^ 2 := by
  let t := blocks n q + 1
  have h : n+q < t * (2*q+1) := by
    apply Nat.lt_of_not_ge
    intro he
    have := (Nat.le_div_iff_mul_le (by omega : 0 < 2*q+1)).mpr he
    change blocks n q + 1 ≤ blocks n q at this
    omega
  have ht : q < 3*t := by
    apply Nat.lt_of_not_ge
    intro hh
    have he := Nat.mul_le_mul_right q hh
    have he' : t ≤ t*q := by
      have : 1 ≤ t := Nat.succ_pos _
      simpa using Nat.mul_le_mul_left t (show 1 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at h
    rw [Nat.mul_assoc] at he
    omega
  have hle := Nat.mul_le_mul_left t (show 2*q+1 ≤ 9*t by omega)
  rw [Nat.mul_left_comm, ← Nat.pow_two] at hle
  change n ≤ 9 * t ^ 2
  omega

theorem negligible (A : Attack) (k : Nat) (ha : RootLocal A k) (d : Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → n ^ d * successes diff A k n < trials k n := by
  obtain ⟨M,hM⟩ := ha
  obtain ⟨C,hC⟩ := exp_dominates_mul (2 * 9 ^ d) (2*d)
  refine ⟨max M (9*C^2+1), fun n hn => ?_⟩
  obtain ⟨q,hq,hl⟩ := hM n (by omega)
  have hb := root_to_blocks n q hq
  have hc : C ≤ blocks n q + 1 := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_left (Nat.le_of_lt h) 2
    omega
  have he := hC _ hc
  rw [Nat.pow_mul, Nat.mul_assoc, ← Nat.mul_pow, Nat.pow_succ 2, Nat.mul_comm _ 2] at he
  have he' := Nat.lt_of_mul_lt_mul_left he
  have hd := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hb d) he'
  by_cases hz : successes diff A k n = 0
  · rw [hz, Nat.mul_zero]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd (Nat.pos_of_ne_zero hz))
      (randomized_upper hl)


/-- Uniform over all local strategies at each n, even when their trees
    depend nonuniformly on the length. -/
def LocalSecurity (q : Nat → Nat) : Prop :=
  ∀ d : Nat, ∃ N, ∀ n : Nat, N ≤ n → ∀ a : Bits → Bits,
    (∀ i, Reads (q n) (fun y => bit (a y) i)) →
    n ^ d * ((words n).filter (fun x => decide (a (diff x) = x))).length < 2 ^ n

/-- A bit-length formulation of b(n) = ω(log n), where b is the number
    of independently constrained centers. -/
def ManyBlocks (q : Nat → Nat) : Prop :=
  ∀ c : Nat, ∃ N, ∀ n : Nat, N ≤ n → c * (n.log2 + 1) < blocks n (q n)

theorem exact_threshold (q : Nat → Nat) : LocalSecurity q ↔ ManyBlocks q := by
  constructor
  · intro h c
    obtain ⟨N,hN⟩ := h (2*c)
    refine ⟨max 2 N,fun n hn => ?_⟩
    obtain ⟨a,ha,he⟩ := (optimum n (q n)).2
    have hs := hN n (by omega) a ha
    rw [← he] at hs
    have hlt := Nat.lt_of_mul_lt_mul_right hs
    have hl : 1 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by simp; omega)
    have lo := Nat.pow_le_pow_left (Nat.log2_self_le (by omega : n ≠ 0)) (2*c)
    rw [← Nat.pow_mul] at lo
    have hx := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt lo hlt)
    apply Nat.lt_of_le_of_lt _ hx
    rw [← Nat.mul_assoc, Nat.mul_comm _ c]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro h d
    obtain ⟨N,hN⟩ := h d
    refine ⟨N,fun n hn a ha => ?_⟩
    have lo := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := n))) d
    rw [← Nat.pow_mul, Nat.mul_comm _ d] at lo
    have lt := Nat.lt_of_le_of_lt lo
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (hN n hn))
    let t := ((words n).filter (fun x => decide (a (diff x) = x))).length
    change n ^ d * t < 2 ^ n
    by_cases hz : t = 0
    · rw [hz, Nat.mul_zero]; exact Nat.pow_pos (by decide)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt (Nat.pos_of_ne_zero hz))
      (upper ha n)

end OWF.Local
