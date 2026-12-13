import OWF.USearch
import OWF.UCount

namespace OWF.Amp

/-- Number of random tapes on which a fixed challenge is not inverted. -/
def failures (f : Bits → Bits) (A : Attack) (k m : Nat) (x : Bits) :=
  ((words (coins k m)).filter (fun r => !(wins f A m r (f x)))).length

private theorem partition (xs : List Bits) (p : Bits → Bool) :
    (xs.filter (fun x => !(p x))).length + (xs.filter p).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

theorem failure_sum (f : Bits → Bits) (A : Attack) (k m : Nat) :
    W m (failures f A k m) + successes f A k m = trials k m := by
  let p := fun r x => wins f A m r (f x)
  have h : W m (failures f A k m) =
      W (coins k m) (fun r => ((words m).filter (fun x => !(p r x))).length) := by
    have h' := W_swap m (coins k m) (fun x r => if !(p r x) then 1 else 0)
    simp only [W, sum_map_indicator] at h'
    exact h'
  rw [h]
  unfold W successes
  rw [← sum_map_add]
  have he (r : Bits) : ((words m).filter (fun x => !(p r x))).length + hits f A m r =
      2 ^ m := (partition (words m) (p r)).trans (words_length m)
  simp only [he, List.map_const', List.sum_replicate_nat, words_length]
  rfl

private theorem indicator_mul (xs : List Bits) (p : Bits → Bool) (a : Nat) :
    (xs.map (fun x => if p x then a else 0)).sum = (xs.filter p).length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, Nat.succ_mul, Nat.add_comm]

/-- Each of t consecutive b-bit blocks must pass p whenever q holds.
Factoring the sum at the first block gives a product bound. -/
private theorem repeat_bound (b t : Nat) (p q : Bits → Bool)
    (h : ∀ r : Bits, r.length = b*t → q r = true →
      ∀ i : Nat, i < t → p ((r.drop (b*i)).take b) = true) :
    ((words (b*t)).filter q).length ≤ ((words b).filter p).length ^ t := by
  induction t generalizing q with
  | zero =>
    apply Nat.le_trans (List.length_filter_le _ _)
    simp
  | succ t ih =>
    rw [Nat.mul_succ, Nat.add_comm, ← sum_map_indicator]
    change W (b + b*t) (fun r => if q r then 1 else 0) ≤ _
    rw [W_split]
    apply Nat.le_trans (W_mono _ (g := fun u =>
      if p u then ((words b).filter p).length ^ t else 0) ?_)
    · rw [W, indicator_mul, Nat.pow_succ, Nat.mul_comm]
      exact Nat.le_refl _
    intro u hu
    have hm (v : Bits) (hv : v.length = b*t) : (u ++ v).length = b*(t+1) := by
      rw [List.length_append, hu, hv, Nat.mul_succ, Nat.add_comm]
    rw [W, sum_map_indicator]
    simp only
    split
    · apply ih (fun v => q (u ++ v))
      intro v hv hq i hi
      have hh := h (u ++ v) (hm v hv) hq (i+1) (by omega)
      rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop] at hh
      have hdrop : (u ++ v).drop b = v := by
        rw [← hu, List.drop_left]
      rw [hdrop] at hh
      exact hh
    · next hno =>
      rw [List.filter_eq_nil_iff.mpr]
      · simp
      intro v hv hq
      have hh := h (u ++ v) (hm v (mem_words.mp hv)) hq 0 (by omega)
      have htake : (u ++ v).take b = u := by
        rw [← hu, List.take_left]
      simp only [Nat.mul_zero, List.drop_zero, htake] at hh
      exact hno hh

private def fresh (A : Attack) (k : Nat) : Univ.Trial :=
  fun z =>
    let b := coins k z.1.1.length
    A (z.1.1, z.1.2.1, (z.1.2.2.drop (b * z.2.length)).take b)

private theorem fresh_poly {A : Attack} (ha : Poly A) (k : Nat) : Poly (fresh A k) := by
  have hlen : UPoly (fun z : (Bits × Bits × Bits) × Bits => coins k z.1.1.length) :=
    ((UPoly.len (Poly.fst.comp Poly.fst)).add (UPoly.const 2)).pow k
  have hoff := hlen.mul (UPoly.len Poly.snd)
  have htape := Poly.snd.comp (Poly.snd.comp
    (Poly.fst (X := Bits × Bits × Bits) (Y := Bits)))
  have h := Poly.take.comp (Poly.pair hlen (Poly.drop.comp (Poly.pair hoff htape)))
  simp only [unary_length] at h
  exact ha.comp ((Poly.fst.comp Poly.fst).pair
    ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair h))

/-- Reuse the challenge but give each trial its own block of coins.
The search accepts only verified preimages. Failure of the combined attack
therefore forces every individual trial to fail. -/
theorem repeat_attack {f : Bits → Bits} (hf : Poly f) {A : Attack} (ha : Poly A)
    (k t : Nat) : ∃ B : Attack, Poly B ∧ ∀ (m : Nat) (x : Bits),
      failures f B (k+t) m x ≤ (failures f A k m x)^((m+2)^t) := by
  have hM : UPoly (fun x : Bits => (x.length + 2)^t - 1) :=
    (((UPoly.len Poly.ident).add (UPoly.const 2)).pow t).sub (UPoly.const 1)
  obtain ⟨B,hB,h⟩ := Univ.search (M := fun m => (m+2)^t - 1) hf (fresh_poly ha k) hM
  refine ⟨B,hB,fun m x => ?_⟩
  have he : coins (k+t) m = coins k m * (m+2)^t := Nat.pow_add _ _ _
  unfold failures
  rw [he]
  apply repeat_bound
  intro r _ hfail i hi
  have hb := h m i (f x) r (by omega)
  simp only [fresh, unary_length] at hb
  simp only [Bool.not_eq_true', Bool.not_eq_false, wins, decide_eq_false_iff_not] at *
  intro hw
  exact hfail (of_decide_eq_true (hb hw.1 hw.2))

end OWF.Amp
