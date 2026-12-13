import OWF.Security
import OWF.Counting

/-!
## A necessary condition on the output distribution

The attack ignores the challenge and uses fresh random input. At length n,
each n-bit string is represented by four random tapes of length n+2.
Exact counting then bounds every fiber at once, without nonuniform advice.
-/

namespace OWF

/-- Number of n-bit inputs with a given output. -/
def fiber (f : Bits → Bits) (n : Nat) (y : Bits) : Nat :=
  ((words n).filter (fun x => decide (y = f x))).length

/-- Sample a fresh input using the first-degree tape budget. -/
def sample : Attack := fun z => z.2.2.drop 2

theorem sample_poly : Poly sample :=
  Poly.drop.comp ((Poly.const [true,true]).pair (Poly.snd.comp Poly.snd))

/-- Number of ordered pairs of n-bit inputs with equal outputs. -/
def collisions (f : Bits → Bits) (n : Nat) :=
  ((words n).map (fun x => fiber f n (f x))).sum

private theorem sum_cat (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

private theorem drop_two_sum (n : Nat) (g : Bits → Nat) :
    ((words (n + 2)).map (fun x => g (x.drop 2))).sum = 4 * ((words n).map g).sum := by
  simp only [words, List.map_append, List.map_map, Function.comp_def, List.drop_succ_cons,
    List.drop_zero, sum_cat]
  exact (fun x : Nat => show (x + x) + (x + x) = 4 * x by omega) _

/-- The factor four cancels the two unused random bits in the denominator. -/
theorem sample_successes (f : Bits → Bits) (n : Nat) :
    successes f sample 1 n = 4 * collisions f n := by
  unfold successes coins collisions
  rw [Nat.pow_one, ← drop_two_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  have hlen : (r.drop 2).length = n := by simp [mem_words.mp hr]
  simp [hits, wins, sample, hlen, fiber]

private theorem filter_length_mul_le_sum {α : Type} (xs : List α) (p : α → Bool)
    (g : α → Nat) (a : Nat) (h : ∀ x, p x = true → a ≤ g x) :
    (xs.filter p).length * a ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · next h' =>
      rw [List.length_cons, Nat.succ_mul]
      have := h x h'
      omega
    · omega

/-- Every pair from one fiber is a collision. -/
theorem fiber_square_le (f : Bits → Bits) (n : Nat) (y : Bits) :
    fiber f n y * fiber f n y ≤ collisions f n := by
  apply filter_length_mul_le_sum (words n) (fun x => decide (y = f x))
    (fun x => fiber f n (f x)) (fiber f n y)
  intro x hx
  rw [of_decide_eq_true hx]
  exact Nat.le_refl _

/-- Independent random inputs collide with negligible probability. -/
theorem Secure.negligible_collisions {f : Bits → Bits} (hf : Secure f) (d : Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → n ^ d * collisions f n < 2 ^ n * 2 ^ n := by
  obtain ⟨N,hN⟩ := hf sample sample_poly 1 d
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [sample_successes, trials, coins, Nat.pow_one, Nat.pow_add, Nat.mul_left_comm,
      Nat.mul_comm (2 ^ n) (2 ^ 2), Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left h

/-- No single output has non-negligible probability, even if chosen
separately at each length. -/
theorem Secure.negligible_fibers {f : Bits → Bits} (hf : Secure f) (d : Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → ∀ y, n ^ d * fiber f n y < 2 ^ n := by
  obtain ⟨N,hN⟩ := hf.negligible_collisions (d + d)
  refine ⟨N, fun n hn y => ?_⟩
  have h := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (n ^ (d + d)) (fiber_square_le f n y))
    (hN n hn)
  rw [Nat.pow_add, Nat.mul_mul_mul_comm] at h
  exact Nat.lt_of_not_ge (fun h' => Nat.not_le_of_lt h (Nat.mul_le_mul h' h'))

private theorem partition_count (xs : List Bits) (p : Bits → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

private theorem cover_length (f : Bits → Bits) (xs ys : List Bits) (a : Nat)
    (hcov : ∀ x ∈ xs, f x ∈ ys)
    (hmax : ∀ y ∈ ys, (xs.filter (fun x => decide (y = f x))).length ≤ a) :
    xs.length ≤ ys.length * a := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x xs => exact absurd (hcov x List.mem_cons_self) (by simp)
  | cons y ys ih =>
    let p := fun x => decide (y = f x)
    let zs := xs.filter (fun x => !(p x))
    have hcov' : ∀ x ∈ zs, f x ∈ ys := by
      intro x hx
      obtain ⟨hx',hxne⟩ := List.mem_filter.mp hx
      rcases List.mem_cons.mp (hcov x hx') with h | h
      · simp [p, h] at hxne
      · exact h
    have hmax' : ∀ z ∈ ys, (zs.filter (fun x => decide (z = f x))).length ≤ a := by
      intro z hz
      exact Nat.le_trans (List.Sublist.filter _ List.filter_sublist).length_le
        (hmax z (List.mem_cons_of_mem _ hz))
    have htail := ih zs hcov' hmax'
    have hhead : (xs.filter p).length ≤ a := hmax y List.mem_cons_self
    have hpart : (xs.filter p).length + zs.length = xs.length := partition_count xs p
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- Every list covering the image eventually has more than n^d entries,
for each fixed d. Take a duplicate-free enumeration for the cardinality bound. -/
theorem Secure.superpolynomial_range {f : Bits → Bits} (hf : Secure f) (d : Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → ∀ ys : List Bits, (∀ x : Bits, x.length = n → f x ∈ ys) →
      n ^ d < ys.length := by
  obtain ⟨N,hN⟩ := hf.negligible_fibers d
  refine ⟨N, fun n hn ys hcov => ?_⟩
  have hne : ys ≠ [] := by
    have hm := hcov (unary n) (unary_length n)
    intro h
    simp [h] at hm
  obtain ⟨y,_,hy⟩ := exists_maximizer ys (fiber f n) hne
  have h := cover_length f (words n) ys (fiber f n y)
    (fun x hx => hcov x (mem_words.mp hx)) hy
  rw [words_length] at h
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le (hN n hn y) h)

end OWF
