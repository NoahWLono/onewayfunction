import OWF.Mask
import OWF.Asymptotic

namespace OWF.Diagonal

abbrev Opponent := Attack × Nat

def score (n : Nat) (o : Opponent) (s : Bits) :=
  successes (mask s) o.1 o.2 n

theorem sum_score (n : Nat) (o : Opponent) :
    ((words n).map (score n o)).sum ≤ 2 ^ (coins o.2 n) * 2 ^ n := by
  unfold score successes
  rw [sum_map_comm (words n) (words (coins o.2 n)) (fun s r => hits (mask s) o.1 n r)]
  simpa only [words_length] using sum_map_le_length_mul (words (coins o.2 n))
    (fun r => ((words n).map (fun s => hits (mask s) o.1 n r)).sum)
    (2^n) (fun r _ => mask_sum n o.1 r)

theorem term_le {α : Type} {xs : List α} {x : α} (hx : x ∈ xs) (f : α → Nat) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih hx; omega

def budget (n : Nat) (os : List Opponent) := (os.map (fun o => coins o.2 n)).sum

def weight (n m : Nat) (o : Opponent) := 2 ^ (m - coins o.2 n)

def total (n : Nat) (os : List Opponent) (s : Bits) :=
  (os.map (fun o => weight n (budget n os) o * score n o s)).sum

theorem normalize {o : Opponent} {os : List Opponent} (ho : o ∈ os) (n : Nat) :
    weight n (budget n os) o * 2 ^ coins o.2 n = 2 ^ budget n os := by
  unfold weight budget
  rw [← Nat.pow_add, Nat.sub_add_cancel (term_le ho (fun z => coins z.2 n))]

theorem mul_sum {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    (xs.map (fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs <;> simp [*, Nat.mul_add]

theorem total_bound (n : Nat) (os : List Opponent) :
    ((words n).map (total n os)).sum ≤ os.length * (2 ^ budget n os * 2 ^ n) := by
  unfold total
  rw [sum_map_comm (words n) os (fun s o => weight n (budget n os) o * score n o s)]
  apply sum_map_le_length_mul
  intro o ho
  rw [mul_sum (words n) (score n o)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (sum_score n o))
  rw [← Nat.mul_assoc, normalize ho]; exact Nat.le_refl _

/-- The first string with total no larger than the proven upper bound on the mean. -/
def chooseMask (n : Nat) (os : List Opponent) : Bits :=
  ((words n).find? (fun s => total n os s ≤ os.length * 2 ^ budget n os)).getD []


theorem choose_spec (n : Nat) (os : List Opponent) :
    (chooseMask n os).length = n ∧ total n os (chooseMask n os) ≤ os.length * 2 ^ budget n os := by
  unfold chooseMask
  cases h : (words n).find? (fun s => decide (total n os s ≤ os.length * 2 ^ budget n os)) with
  | some s =>
    have he := List.find?_some h
    exact ⟨mem_words.mp (List.mem_of_find?_eq_some h), of_decide_eq_true he⟩
  | none =>
    have hm := sum_map_mono (words n)
      (f := fun _ => os.length * 2 ^ budget n os + 1) (g := total n os)
      (fun s hs => Nat.lt_of_not_ge (fun e => List.find?_eq_none.mp h s hs (decide_eq_true e)))
    have hc := Nat.le_trans hm (total_bound n os)
    rw [List.map_const', List.sum_replicate_nat, words_length, Nat.mul_comm (2^n),
      Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hc
    have : 0 < 2^n := Nat.pow_pos (by decide)
    omega

theorem score_bound {o : Opponent} {os : List Opponent} (ho : o ∈ os) (n : Nat) :
    score n o (chooseMask n os) ≤ os.length * 2 ^ coins o.2 n := by
  apply Nat.le_of_mul_le_mul_left (c := weight n (budget n os) o) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm, normalize ho]
  exact Nat.le_trans (term_le ho (fun z => weight n (budget n os) z *
    score n z (chooseMask n os))) (choose_spec n os).2

def opponents (E : Nat → Opponent) (n : Nat) := (List.range n).map E

def diagonal (E : Nat → Opponent) (x : Bits) :=
  mask (chooseMask x.length (opponents E x.length)) x

@[simp] theorem diagonal_length (E : Nat → Opponent) (x : Bits) :
    (diagonal E x).length = x.length := by simp [diagonal]

@[simp] theorem self_inverse (E : Nat → Opponent) (x : Bits) :
    diagonal E (diagonal E x) = x := by simp [diagonal]

theorem success_eq (E : Nat → Opponent) (n : Nat) (A : Attack) (k : Nat) :
    successes (diagonal E) A k n =
      score n (A,k) (chooseMask n (opponents E n)) := by
  unfold score successes
  congr 1
  apply List.map_congr_left
  intro r _
  unfold hits
  congr 1
  apply List.filter_congr
  intro x hx
  have h := mem_words.mp hx
  let s := chooseMask n (opponents E n)
  have he : diagonal E x = mask s x := by simp [diagonal, h, s]
  rw [he]
  let z := A (unary n, mask s x, r)
  change decide (z.length = n ∧ diagonal E z = mask s x) =
    decide (z.length = n ∧ mask s z = mask s x)
  by_cases hz : z.length = n
  · simp only [diagonal, hz, s]
  · simp [hz]

theorem finite_security {E : Nat → Opponent} {n i : Nat} (hi : i < n) :
    successes (diagonal E) (E i).1 (E i).2 n ≤ n * 2 ^ coins (E i).2 n := by
  have hm : E i ∈ opponents E n := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  rw [success_eq]
  simpa only [opponents, List.length_map, List.length_range] using score_bound hm n

theorem secure_of_cover {E : Nat → Opponent}
    (hc : ∀ A : Attack, Poly A → ∀ k : Nat, ∃ i, E i = (A,k)) :
    Secure (diagonal E) := by
  intro A ha k d
  obtain ⟨i,hi⟩ := hc A ha k
  obtain ⟨M,hM⟩ := exp_dominates_mul 1 (d+1)
  refine ⟨max M (i+1), fun n hn => ?_⟩
  have h := finite_security (E := E) (show i < n by omega)
  rw [hi] at h
  have he := hM n (by omega)
  rw [Nat.one_mul, Nat.pow_succ] at he
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
  change n ^ d * (n * 2 ^ coins k n) < 2 ^ coins k n * 2 ^ n
  rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ coins k n)]
  exact Nat.mul_lt_mul_of_pos_right he (Nat.pow_pos (by decide))

end OWF.Diagonal
