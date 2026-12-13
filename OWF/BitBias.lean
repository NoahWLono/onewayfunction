import OWF.BitGame

namespace OWF.BitGame

/-!
The two joint laws have exactly the same public marginal. For each public
output the excess probability of true equals the deficit of false. The
total variation distance therefore equals the sum of just one absolute
difference per output, normalized by the common size of the experiment.
-/

private def distinct : List Bits → List Bits
  | [] => []
  | y :: ys => if y ∈ ys then distinct ys else y :: distinct ys

private theorem mem_distinct (y : Bits) (ys : List Bits) : y ∈ distinct ys ↔ y ∈ ys := by
  induction ys with
  | nil => simp [distinct]
  | cons z ys ih =>
    rw [distinct]
    split
    · next hz =>
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hz) id⟩
    · simp only [List.mem_cons, ih]

private theorem nodup_distinct (ys : List Bits) : (distinct ys).Nodup := by
  induction ys with
  | nil => simp [distinct]
  | cons z ys ih =>
    rw [distinct]
    split
    · exact ih
    · next h => exact List.nodup_cons.mpr ⟨fun e => h ((mem_distinct _ _).mp e), ih⟩

/-- Each possible public observation occurs exactly once. -/
def support (g : Bits → Bits) (n : Nat) := distinct ((words n).map g)

theorem support_nodup (g : Bits → Bits) (n : Nat) : (support g n).Nodup :=
  nodup_distinct _

theorem mem_support (g : Bits → Bits) (n : Nat) (y : Bits) :
    y ∈ support g n ↔ ∃ x : Bits, x.length = n ∧ g x = y := by
  simp only [support, mem_distinct, List.mem_map, mem_words]

/-- Counts of true labels in the real and simulated experiments above y. -/
def realOnes (g : Bits → Bits) (label : Bits → Bool) (n b : Nat) (y : Bits) :=
  IL.count (IL.fiber g n y) label * 2^b

def simulatedOnes (g : Bits → Bits) (n b : Nat) (A : Bits → Bits → Bool) (y : Bits) :=
  (IL.fiber g n y).length * IL.count (words b) (A y)

/-- Absolute discrepancy at y, counted on input and tape pairs. -/
def discrepancy (g : Bits → Bits) (label : Bits → Bool) (n b : Nat)
    (A : Bits → Bits → Bool) (y : Bits) :=
  let u := realOnes g label n b y
  let v := simulatedOnes g n b A y
  (u-v) + (v-u)

/-- Absolute conditional bit bias averaged over the public observation,
    multiplied by 2^n * 2^b. -/
def bias (g : Bits → Bits) (label : Bits → Bool) (n b : Nat) (A : Bits → Bits → Bool) :=
  ((support g n).map (discrepancy g label n b A)).sum

private theorem sum_single (ys : List Bits) (z : Bits) (a : Nat) (hd : ys.Nodup) :
    (ys.map (fun y => if z = y then a else 0)).sum = if z ∈ ys then a else 0 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy,hd⟩ := List.nodup_cons.mp hd
    by_cases h : z = y
    · subst z; simp [ih hd, hy]
    · simp [h, ih hd]

theorem by_fiber (g : Bits → Bits) (n : Nat) (f : Bits → Nat) :
    W n f = ((support g n).map (fun y => IL.total (IL.fiber g n y) f)).sum := by
  let s := fun x y => if g x = y then f x else 0
  have inner (xs : List Bits) (y : Bits) :
      (xs.map (fun x => s x y)).sum =
        IL.total (xs.filter (fun x => decide (g x = y))) f := by
    unfold IL.total
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : g x = y <;> simp only [List.map_cons, List.sum_cons, ih, List.filter_cons,
        decide_eq_true_eq, show s x y = _ from rfl] <;> simp [s,h]
  calc
    W n f = ((words n).map (fun x => ((support g n).map (s x)).sum)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      have hm := (mem_support g n (g x)).mpr ⟨x, mem_words.mp hx, rfl⟩
      exact ((sum_single _ (g x) (f x) (support_nodup g n)).trans (if_pos hm)).symm
    _ = _ := by
      rw [sum_map_comm (words n) (support g n) s]
      simp only [inner, IL.fiber]

/-- Event mass on a Boolean space with total mass T and true mass u. -/
private def mass (T u : Nat) (p : Bool → Bool) :=
  (if p true then u else 0) + (if p false then T-u else 0)

private theorem mass_count (xs : List Bits) (q : Bits → Bool) (p : Bool → Bool) :
    IL.total xs (fun x => if p (q x) then 1 else 0) =
      mass xs.length (IL.count xs q) p := by
  have hf : IL.count xs q + IL.count xs (fun x => !(q x)) = xs.length := by
    unfold IL.count
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases h : q x <;> simp only [List.filter_cons, h, Bool.not_true, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
  have he (x : Bits) :
      (if p (q x) then 1 else 0) =
        (if q x then (if p true then 1 else 0) else 0) +
        (if !(q x) then (if p false then 1 else 0) else 0) := by
    cases q x <;> simp
  unfold IL.total mass
  rw [show xs.length - IL.count xs q = IL.count xs (fun x => !(q x)) by omega]
  simp only [he, sum_map_add]
  cases ht : p true <;> cases hb : p false <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ite_self, IL.count, sum_map_indicator, List.map_const', List.sum_replicate_nat, Nat.mul_zero]

private theorem mul_mass (a T u : Nat) (p : Bool → Bool) :
    a * mass T u p = mass (a*T) (a*u) p := by
  unfold mass
  cases p true <;> cases p false <;> simp [Nat.mul_add, Nat.mul_sub]

private theorem sum_mul (ys : List Bits) (g : Bits → Nat) (t : Nat) :
    (ys.map g).sum * t = (ys.map (fun y => g y * t)).sum := by
  induction ys <;> simp [*, Nat.add_mul]

private def trialsAt (g : Bits → Bits) (n b : Nat) (y : Bits) :=
  (IL.fiber g n y).length * 2^b

private theorem actual_mass (g : Bits → Bits) (label : Bits → Bool) (n b : Nat) (P : Event) :
    actual g label n P * 2^b = ((support g n).map (fun y =>
      mass (trialsAt g n b y) (realOnes g label n b y) (P y))).sum := by
  unfold actual
  rw [by_fiber g, sum_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  have he :
      IL.total (IL.fiber g n y) (fun x => if P (g x) (label x) then 1 else 0) =
      IL.total (IL.fiber g n y) (fun x => if P y (label x) then 1 else 0) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    have hx' : g x = y := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [hx']
  rw [he, mass_count, Nat.mul_comm, mul_mass, trialsAt, realOnes,
    Nat.mul_comm (2^b), Nat.mul_comm (2^b)]

private theorem pretend_mass (g : Bits → Bits) (n b : Nat) (A : Bits → Bits → Bool) (P : Event) :
    pretend g n b A P = ((support g n).map (fun y =>
      mass (trialsAt g n b y) (simulatedOnes g n b A y) (P y))).sum := by
  unfold pretend
  rw [by_fiber g]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  have he :
      IL.total (IL.fiber g n y) (fun x => W b (fun r => if P (g x) (A (g x) r) then 1 else 0)) =
      IL.total (IL.fiber g n y) (fun _ =>
        IL.total (words b) (fun r => if P y (A y r) then 1 else 0)) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    have hx' : g x = y := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [hx']
    rfl
  rw [he, mass_count (words b) (A y) (P y)]
  simp only [words_length, IL.total, List.map_const', List.sum_replicate_nat, mul_mass]
  rfl

/-- An event attaining the signed maximum. It accepts true when the true
    label is more frequent in the real sample, and false otherwise. -/
def optimal (g : Bits → Bits) (label : Bits → Bool) (n b : Nat)
    (A : Bits → Bits → Bool) : Event := fun y bit =>
  if simulatedOnes g n b A y ≤ realOnes g label n b y then bit else !bit

theorem optimal_attains (g : Bits → Bits) (label : Bits → Bool) (n b : Nat)
    (A : Bits → Bits → Bool) :
    actual g label n (optimal g label n b A) * 2^b =
      pretend g n b A (optimal g label n b A) + bias g label n b A := by
  rw [actual_mass, pretend_mass, bias, ← sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  have hu : realOnes g label n b y ≤ trialsAt g n b y :=
    Nat.mul_le_mul_right _ (List.length_filter_le _ _)
  have hv : simulatedOnes g n b A y ≤ trialsAt g n b y :=
    Nat.mul_le_mul_left _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (words_length _)))
  unfold mass optimal discrepancy
  by_cases h : simulatedOnes g n b A y ≤ realOnes g label n b y <;> simp [h] <;> omega

theorem event_le (g : Bits → Bits) (label : Bits → Bool) (n b : Nat)
    (A : Bits → Bits → Bool) (P : Event) :
    actual g label n P * 2^b ≤ pretend g n b A P + bias g label n b A := by
  rw [actual_mass, pretend_mass, bias, ← sum_map_add]
  apply sum_map_mono
  intro y _
  have hu : realOnes g label n b y ≤ trialsAt g n b y :=
    Nat.mul_le_mul_right _ (List.length_filter_le _ _)
  have hv : simulatedOnes g n b A y ≤ trialsAt g n b y :=
    Nat.mul_le_mul_left _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (words_length _)))
  unfold mass discrepancy
  cases P y true <;> cases P y false <;> simp <;> omega

theorem close_iff_bias (g : Bits → Bits) (label : Bits → Bool) (n b : Nat)
    (A : Bits → Bits → Bool) (D : Nat) :
    close g label n b A D ↔ D * bias g label n b A ≤ 2^n * 2^b := by
  constructor
  · intro h
    have hp := h (optimal g label n b A)
    rw [optimal_attains, Nat.mul_add] at hp
    exact Nat.le_of_add_le_add_left hp
  · intro h P
    have hp := Nat.mul_le_mul_left D (event_le g label n b A P)
    rw [Nat.mul_add] at hp
    exact Nat.le_trans hp (Nat.add_le_add_left h _)

end OWF.BitGame
