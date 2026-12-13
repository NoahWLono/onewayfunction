import OWF.Security
import OWF.Counting
import OWF.Asymptotic

/-!
## Double-length pseudorandom generators imply one-way functions

Use integer counts for both experiments. Each uniform sample space is
the Cartesian product of challenges and independent random tapes.
-/

namespace OWF

/-- Acceptances on a generated challenge and a fresh tape. -/
def realAccept (g : Bits → Bits) (D : Test) (k n : Nat) : Nat :=
  ((words (coins k n)).map (fun r =>
    ((words n).filter (fun x => D (unary n, g x, r))).length)).sum

/-- Acceptances on a uniformly random double-length challenge and a fresh tape. -/
def uniformAccept (D : Test) (k n : Nat) : Nat :=
  ((words (coins k n)).map (fun r =>
    ((words (n + n)).filter (fun y => D (unary n, y, r))).length)).sum

/-- Numerator of absolute distinguishing advantage with common denominator
`trials k n * 2 ^ n`. Natural subtraction truncates in the smaller direction. -/
def gap (g : Bits → Bits) (D : Test) (k n : Nat) : Nat :=
  let real := realAccept g D k n * 2 ^ n
  let random := uniformAccept D k n
  max (real - random) (random - real)

/-- No efficient test distinguishes with non-negligible absolute advantage. -/
def Pseudorandom (g : Bits → Bits) : Prop :=
  ∀ D : Test, Poly D → ∀ k d : Nat, ∃ N, ∀ n : Nat, N ≤ n →
    n ^ d * gap g D k n < trials k n * 2 ^ n

/-- The double-length PRG assumption in this function algebra. -/
structure Generator (g : Bits → Bits) : Prop where
  efficient : Poly g
  doubles : ∀ x, (g x).length = x.length + x.length
  secure : Pseudorandom g

/-- Run the attacker, then verify its claimed preimage and length. -/
def verifyTest (g : Bits → Bits) (A : Attack) : Test :=
  fun p => decide ((A p).length = p.1.length ∧ g (A p) = p.2.1)

theorem verifyTest_poly {g : Bits → Bits} {A : Attack}
    (hg : Poly g) (ha : Poly A) : Poly (verifyTest g A) := by
  have hlen : Poly (fun p : Bits × Bits × Bits =>
      decide (unary (A p).length = unary p.1.length)) :=
    Poly.eqB.comp ((Poly.size.comp ha).pair (Poly.size.comp Poly.fst))
  have hval : Poly (fun p : Bits × Bits × Bits => decide (g (A p) = p.2.1)) :=
    Poly.eqB.comp ((hg.comp ha).pair (Poly.fst.comp Poly.snd))
  have hu : ∀ n m, unary n = unary m ↔ n = m := by
    intro n m
    exact ⟨fun h => by simpa using congrArg List.length h, congrArg unary⟩
  unfold verifyTest
  simpa only [Bool.decide_and, hu] using hlen.conj hval

theorem verifyTest_unary (g : Bits → Bits) (A : Attack) (n : Nat) (y r : Bits) :
    verifyTest g A (unary n, y, r) = wins g A n r y := by
  simp only [verifyTest, wins, unary_length]

theorem realAccept_verify (g : Bits → Bits) (A : Attack) (k n : Nat) :
    realAccept g (verifyTest g A) k n = successes g A k n := by
  unfold realAccept successes hits
  simp only [verifyTest_unary]

theorem uniformAccept_verify_le (g : Bits → Bits) (A : Attack) (k n : Nat) :
    uniformAccept (verifyTest g A) k n ≤ trials k n := by
  unfold uniformAccept trials
  rw [← words_length (coins k n)]
  apply sum_map_le_length_mul
  intro r _
  simp only [verifyTest_unary, wins]
  exact range_bound n (n + n) g (fun y => A (unary n, y, r))

/-- At every length, inversion probability is bounded by the absolute
advantage of the verifier plus 2^(-n). This holds for arbitrary functions. -/
theorem scaled_success_le (g : Bits → Bits) (A : Attack) (k n : Nat) :
    successes g A k n * 2 ^ n ≤ gap g (verifyTest g A) k n + trials k n := by
  have := uniformAccept_verify_le g A k n
  unfold gap
  simp only [realAccept_verify]
  omega

/-- Absorb the two negligible summands by applying the security hypothesis
with one more power of n and using exponential domination. -/
private theorem absorb {s a t n d : Nat} (hn : 2 ≤ n)
    (he : 2 * n ^ d < 2 ^ n)
    (ha : n ^ (d + 1) * a < t * 2 ^ n)
    (hs : s * 2 ^ n ≤ a + t) : n ^ d * s < t := by
  have h₁ : 2 * (n ^ d * a) < t * 2 ^ n := by
    rw [Nat.pow_succ, Nat.mul_comm (n ^ d) n, Nat.mul_assoc] at ha
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) ha
  have h₂ : 2 * (n ^ d * t) ≤ t * 2 ^ n := by
    rw [← Nat.mul_assoc, Nat.mul_comm t]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt he)
  have h₃ := Nat.mul_le_mul_left (n ^ d) hs
  rw [← Nat.mul_assoc, Nat.mul_add] at h₃
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ n)
  omega

theorem Generator.oneWay {g : Bits → Bits} (hg : Generator g) : OneWay g := by
  refine ⟨hg.efficient, ?_⟩
  intro A ha k d
  obtain ⟨N, hN⟩ := hg.secure (verifyTest g A) (verifyTest_poly hg.efficient ha) k (d + 1)
  obtain ⟨M, hM⟩ := exp_dominates d
  refine ⟨max 2 (max M N), fun n hn => ?_⟩
  exact absorb (by omega) (hM n (by omega)) (hN n (by omega)) (scaled_success_le g A k n)

theorem generator_implies_owf (h : ∃ g, Generator g) : ExistsOWF := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, hg.oneWay⟩

end OWF
