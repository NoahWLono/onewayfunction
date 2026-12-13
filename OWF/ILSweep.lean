import OWF.ILBase

namespace OWF.IL

private theorem block_append (b j : Nat) (u v : Bits) (h : b*(j+1) ≤ u.length) :
    block b j (u ++ v) = block b j u := by
  rw [Nat.mul_succ] at h
  unfold block
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
  rw [List.length_drop]
  omega

private theorem retry_append (b : Nat) (A : Bits → Bits) (prev u v : Bits)
    (t : Nat) (h : b*t ≤ u.length) :
    retry b A prev (u ++ v) t = retry b A prev u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [retry, retry, block_append b t u v h, ih (by rw [Nat.mul_succ] at h; omega)]

private theorem sweep_append (b t : Nat) (A : Nat → Bits → Bits) (u v : Bits)
    (k : Nat) (h : b*t*k ≤ u.length) :
    sweep b t A (u ++ v) k = sweep b t A u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sweep, sweep, block_append (b*t) k u v h, ih (by rw [Nat.mul_succ] at h; omega)]

private theorem W_ext (b : Nat) {p q : Bits → Nat}
    (h : ∀ x, x.length = b → p x = q x) : W b p = W b q := by
  unfold W
  exact congrArg List.sum (List.map_congr_left (fun x hx => h x (mem_words.mp hx)))

private theorem W_hits (b : Nat) (A : Bits → Bits) (P : Bits → Bool) :
    W b (fun r => if P (A r) then 1 else 0) = hits b A P :=
  sum_map_indicator (words b) (fun r => P (A r))

private theorem W_indicator (b : Nat) (A : Bits → Bits) (P : Bits → Bool) (c : Nat) :
    W b (fun r => if P (A r) then c else 0) = hits b A P * c := by
  unfold W hits count
  induction words b with
  | nil => simp
  | cons r rs ih =>
    cases h : P (A r) <;> simp [ih, h, Nat.succ_mul] <;> omega

private theorem invalid_hits (b : Nat) (A : Bits → Bits) :
    hits b A (fun z => !valid z) = 2^b - hits b A valid := by
  have h := List.length_eq_countP_add_countP (l := words b) (fun z => valid (A z))
  simp only [words_length, List.countP_eq_length_filter, Bool.not_eq_true,
      decide_eq_false_iff_not, Bool.decide_eq_false] at h
  unfold hits count
  simp only
  omega

/-- One update on a fresh block. The previous answer contributes exactly
on the tapes where the new answer is invalid. -/
private theorem update_count (b n : Nat) (A prev next : Bits → Bits) (P : Bits → Bool)
    (h : ∀ u v : Bits, u.length = n → v.length = b →
      next (u ++ v) = update (A v) (prev u)) :
    hits (n+b) next P = hits b A (positive P) * 2^n +
      (2^b - hits b A valid) * hits n prev P := by
  rw [← W_hits, W_split, W_swap n b, ← invalid_hits,
      ← W_indicator b A (positive P), ← W_indicator b A (fun z => !valid z)]
  rw [show ∀ (f g : Bits → Nat), W b f + W b g = W b (fun x => f x + g x) from
    fun f g => (sum_map_add (words b) f g).symm]
  apply W_ext
  intro v hv
  apply Eq.trans (b := W n (fun u => if P (update (A v) (prev u)) then 1 else 0))
  · exact W_ext n (fun u hu => by rw [h u v hu hv])
  cases he : valid (A v) with
  | false => simp only [positive, update, he, W_hits]; simp
  | true => simp only [positive, update, he, W_const]; cases hp : P (A v) <;> simp [hp, W_const]

/-- The state after k complete levels and i trials of the current level.
The partial level reads the suffix of the tape beyond the first b*t*k bits. -/
private def partialLevel (b t : Nat) (A : Nat → Bits → Bits) (k i : Nat) (r : Bits) :=
  retry b (A k) (sweep b t A r k) (r.drop (b*t*k)) i

private theorem partial_step (b t : Nat) (A : Nat → Bits → Bits) (k i : Nat) (u v : Bits)
    (hu : u.length = b*t*k + b*i) (hv : v.length = b) :
    partialLevel b t A k (i+1) (u ++ v) =
      update (A k v) (partialLevel b t A k i u) := by
  have hw : (u.drop (b*t*k)).length = b*i := by rw [List.length_drop, hu]; omega
  unfold partialLevel
  rw [retry, sweep_append b t A u v k (by omega),
    List.drop_append_of_le_length (by omega), retry_append _ _ _ _ _ i (by omega)]
  have hc : block b i (u.drop (b*t*k) ++ v) = v := by
    rw [block, ← hw, List.drop_left, ← hv, List.take_length]
  rw [hc]

private theorem complete_level (b t : Nat) (A : Nat → Bits → Bits) (k : Nat) (P : Bits → Bool) :
    hits (b*t*(k+1)) (fun r => sweep b t A r (k+1)) P =
      hits (b*t*k+b*t) (partialLevel b t A k t) P := by
  rw [Nat.mul_succ (b*t) k, ← W_hits, ← W_hits]
  apply W_ext
  intro r hr
  have hl : (r.drop (b*t*k)).length ≤ b*t := by rw [List.length_drop]; omega
  simp only [sweep, block, List.take_of_length_le hl, partialLevel]

private theorem propagate {C U E H N p q F M : Nat}
    (hp : C*p ≤ U*q) (hH : C*H ≤ U*N + E) (hM : q + F = M) :
    C * (p*N + F*H) ≤ U * (N*M) + E*F := by
  calc
    C * (p*N + F*H) = C*p*N + F*(C*H) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_left_comm C F]
    _ ≤ U*q*N + F*(U*N+E) := Nat.add_le_add (Nat.mul_le_mul_right _ hp)
        (Nat.mul_le_mul_left _ hH)
    _ = U * (N*M) + E*F := by
      rw [Nat.mul_add F, ← hM, Nat.mul_add N, Nat.mul_add U]
      ac_rfl

/-- If a previous count obeys a bound up to E extra weighted hits,
then t fresh trials multiply the excess by the number of all-invalid tapes. -/
private theorem level_bound {b t k C U E : Nat} {A : Nat → Bits → Bits} {P : Bits → Bool}
    (hb : C * hits b (A k) (positive P) ≤ U * hits b (A k) valid)
    (hprev : C * hits (b*t*k) (fun r => sweep b t A r k) P ≤ U * 2^(b*t*k) + E) :
    C * hits (b*t*(k+1)) (fun r => sweep b t A r (k+1)) P ≤
      U * 2^(b*t*(k+1)) + E * (2^b - hits b (A k) valid)^t := by
  have hv : hits b (A k) valid ≤ 2^b := by
    unfold hits count
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (words_length b))
  have hh (i : Nat) :
      C * hits (b*t*k+b*i) (partialLevel b t A k i) P ≤
        U * 2^(b*t*k+b*i) + E * (2^b - hits b (A k) valid)^i := by
    induction i with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
      exact hprev
    | succ i ih =>
      rw [Nat.mul_succ b i, ← Nat.add_assoc (b*t*k) (b*i),
        update_count b _ (A k) (partialLevel b t A k i) _ P (partial_step b t A k i),
        Nat.pow_add _ (b*t*k+b*i) b, Nat.pow_succ, ← Nat.mul_assoc E]
      exact propagate hb ih (by omega)
  rw [complete_level, Nat.mul_succ (b*t) k]
  exact hh t

/-- The first reliable level suppresses arbitrary earlier output. Every
later level preserves the resulting upper bound under the same bias condition. -/
theorem sweep_bound_core {b t L j D s a : Nat} {A : Nat → Bits → Bits} {P : Bits → Bool}
    (hj : j < L)
    (hbiased : ∀ k, j ≤ k → k < L →
      (D-2)*s * hits b (A k) (positive P) ≤ D*a * hits b (A k) valid)
    (hdecay : D * (2^b - hits b (A j) valid)^t ≤ (2^b)^t) :
    (D-2)*s * hits (b*t*L) (fun r => sweep b t A r L) P ≤ (D*a+s) * 2^(b*t*L) := by
  have hstart : (D-2)*s * hits (b*t*j) (fun r => sweep b t A r j) P ≤
      D*a * 2^(b*t*j) + (D-2)*s * 2^(b*t*j) := by
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply Nat.mul_le_mul_left
    unfold hits count
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (words_length _))
  have he : (D-2)*s * 2^(b*t*j) * (2^b - hits b (A j) valid)^t ≤
      s * 2^(b*t*(j+1)) := by
    rw [Nat.mul_succ (b*t) j, Nat.pow_add, Nat.pow_mul 2 b t]
    calc
      _ = s * (2^(b*t*j) * ((D-2) * (2^b - hits b (A j) valid)^t)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le D 2)) hdecay))
  have first := level_bound (hbiased j (Nat.le_refl _) hj) hstart
  have inv (k : Nat) (hk : j+1 ≤ k) (ht : k ≤ L) :
      (D-2)*s * hits (b*t*k) (fun r => sweep b t A r k) P ≤ (D*a+s) * 2^(b*t*k) := by
    induction hk with
    | refl =>
      rw [Nat.add_mul]
      exact Nat.le_trans first (Nat.add_le_add_left he _)
    | @step k hk ih =>
      have bias := Nat.le_trans (hbiased k (Nat.le_trans (Nat.le_succ j) hk) ht)
        (Nat.mul_le_mul_right _ (Nat.le_add_right (D*a) s))
      have prev := ih (by omega)
      simpa only [Nat.zero_mul, Nat.add_zero] using
        level_bound (E := 0) (t := t) bias (by simpa using prev)
  exact inv L hj (Nat.le_refl _)

/-- The sweep estimate specialized to the parameter range used for hash isolation. -/
theorem sweep_bound {b t L j D s a : Nat} {A : Nat → Bits → Bits} {P : Bits → Bool}
    (hj : j < L) (_hD : 4 ≤ D) (_hs : 0 < s) (_ha : a ≤ s)
    (hbiased : ∀ k, j ≤ k → k < L →
      (D-2)*s * hits b (A k) (positive P) ≤ D*a * hits b (A k) valid)
    (hdecay : D * (2^b - hits b (A j) valid)^t ≤ (2^b)^t) :
    (D-2)*s * hits (b*t*L) (fun r => sweep b t A r L) P ≤ (D*a+s) * 2^(b*t*L) :=
  sweep_bound_core hj hbiased hdecay

end OWF.IL
