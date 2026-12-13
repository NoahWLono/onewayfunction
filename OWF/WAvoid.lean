import OWF.WProduct
import OWF.UCount

namespace OWF.Amp

/-- No selected block belongs to the bad set. -/
def avoids (bad : Bits → Bool) (m t : Nat) (x : Bits) :=
  (List.range t).all (fun i => !(bad (block m i x)))

private theorem avoids_cons (bad : Bits → Bool) (m t : Nat) (x y : Bits)
    (hx : x.length = m) :
    avoids bad m (t+1) (x ++ y) = (!bad x && avoids bad m t y) := by
  have first : block m 0 (x ++ y) = x := by
    rw [block, Nat.mul_zero, List.drop_zero, ← hx, List.take_left]
  have rest (i : Nat) : block m (i+1) (x ++ y) = block m i y := by
    rw [block, Nat.mul_succ, Nat.add_comm, ← hx, List.drop_append, block, hx]
  simp only [avoids, List.range_succ_eq_map, List.all_cons, first, List.all_map,
    Function.comp_def, rest]

private theorem weighted (xs : List Bits) (p : Bits → Bool) (a : Nat) :
    (xs.map (fun x => if p x then a else 0)).sum = (xs.filter p).length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [hx, ih, List.filter_cons, Nat.succ_mul, Nat.add_comm]

private theorem count_split (m n : Nat) (f p q : Bits → Bool)
    (h : ∀ x y : Bits, x.length = m → f (x ++ y) = (p x && q y)) :
    ((words (m+n)).filter f).length =
      ((words m).filter p).length * ((words n).filter q).length := by
  rw [← sum_map_indicator]
  change W (m+n) _ = _
  rw [W_split, ← weighted]
  unfold W
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  simp only [h x _ (mem_words.mp hx)]
  cases e : p x <;> simp [sum_map_indicator, List.map_const', List.sum_replicate_nat]

/-- The t disjoint m-bit blocks are independent under uniform sampling.
    An unused suffix of b bits contributes an exact factor of 2^b. -/
theorem avoid_count (bad : Bits → Bool) (m t b : Nat) :
    ((words (m*t+b)).filter (avoids bad m t)).length =
      ((words m).filter (fun x => !(bad x))).length ^ t * 2^b := by
  induction t with
  | zero =>
    have e : avoids bad m 0 = fun _ => true := by funext; rfl
    simp [e]
    rw [List.filter_eq_self.mpr (by intros; rfl), words_length]
  | succ t ih =>
    rw [show m*(t+1)+b = m+(m*t+b) by rw [Nat.mul_succ]; omega,
      count_split m (m*t+b) _ (fun x => !(bad x)) (avoids bad m t) (avoids_cons bad m t),
      ih, Nat.pow_succ', Nat.mul_assoc]

private theorem pointwise (g : Bool) (p : Nat → Bool) (is : List Nat) :
    (if g then 1 else 0) ≤
      (if is.all (fun i => !(p i)) then 1 else 0) +
        (is.map (fun i => if g && p i then 1 else 0)).sum := by
  induction is with
  | nil => cases g <;> simp
  | cons i is ih =>
    cases g <;> cases h : p i <;> simp [h] at ih ⊢ <;> omega

/-- A successful input either avoids the bad set or succeeds with some
    block in the bad set. This bound does not require independence. -/
theorem union_bound (bad good : Bits → Bool) (m t n : Nat) :
    ((words n).filter good).length ≤
      ((words n).filter (avoids bad m t)).length +
      ((List.range t).map (fun i =>
        ((words n).filter (fun x => good x && bad (block m i x))).length)).sum := by
  have h := sum_map_mono (words n)
    (f := fun x => if good x then 1 else 0)
    (g := fun x => (if avoids bad m t x then 1 else 0) +
      ((List.range t).map (fun i => if good x && bad (block m i x) then 1 else 0)).sum)
    (fun x _ => pointwise (good x) (fun i => bad (block m i x)) (List.range t))
  rw [sum_map_add, sum_map_comm (words n) (List.range t)
    (fun x i => if good x && bad (block m i x) then 1 else 0)] at h
  simpa only [sum_map_indicator] using h

end OWF.Amp
