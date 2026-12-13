import OWF.Probes

namespace OWF

/-- Parity of k consecutive coordinates starting at i. -/
private def segment (y : Bits) (i : Nat) : Nat → Bool
  | 0 => false
  | k+1 => segment y i k ^^ bit y (i+k)

private theorem segment_diff (x : Bits) (i k : Nat) :
    segment (diff x) i k = (bit x i ^^ bit x (i+k)) := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    rw [segment, ih, bit_diff, ← Nat.add_assoc]
    simp [← Bool.xor_assoc]

private theorem segment_reads (i k q : Nat) (hk : k ≤ q) :
    Reads q (fun y => segment y i k) := by
  induction k generalizing q with
  | zero => exact .leaf _ _
  | succ k ih =>
    cases q with
    | zero => omega
    | succ q =>
      have h : Reads 1 (fun y => bit y (i+k)) := by
        simpa using Reads.ask (i+k) (.leaf 0 false) (.leaf 0 true)
      exact (ih q (by omega)).combine h (· ^^ ·)

private def center (q j : Nat) := (2*q+1) * j + q

private theorem center_lt (n q j : Nat) :
    center q j < n ↔ j < (n+q)/(2*q+1) := by
  change center q j + 1 ≤ n ↔ j + 1 ≤ (n+q)/(2*q+1)
  rw [Nat.le_div_iff_mul_le (by omega),
    Nat.mul_comm (j+1), Nat.mul_succ]
  unfold center
  omega

private theorem center_div (q j : Nat) : center q j / (2*q+1) = j := by
  unfold center
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]

private def estimate (q i : Nat) (y : Bits) :=
  let c := center q (i / (2*q+1))
  if i ≤ c then segment y i (c-i) else segment y c (i-c)

private theorem estimate_reads (q i : Nat) : Reads q (estimate q i) := by
  have := Nat.div_add_mod i (2*q+1)
  have := Nat.mod_lt i (show 0 < 2*q+1 by omega)
  unfold estimate center
  dsimp only
  split
  · exact segment_reads _ _ _ (by omega)
  · exact segment_reads _ _ _ (by omega)

private theorem estimate_diff (q i : Nat) (x : Bits) :
    estimate q i (diff x) = (bit x i ^^ bit x (center q (i / (2*q+1)))) := by
  unfold estimate
  dsimp only
  split
  next h => rw [segment_diff, Nat.add_sub_of_le h]
  next h => rw [segment_diff, Nat.add_sub_of_le (Nat.le_of_not_ge h), Bool.xor_comm]

/-- Guess the center bit of each block to be false, then recover the
    distance-at-most-q neighbors by telescoping adjacent differences.
    The center of a final short block may lie beyond the word. -/
def localDecoder (n q : Nat) (y : Bits) : Bits :=
  (List.range n).map fun i => estimate q i y

@[simp] theorem localDecoder_length (n q : Nat) (y : Bits) :
    (localDecoder n q y).length = n := by simp [localDecoder]

private theorem bit_decoder (n q i : Nat) (hi : i < n) (y : Bits) :
    bit (localDecoder n q y) i = estimate q i y := by
  simp [bit, localDecoder, List.getElem?_range hi]

theorem localDecoder_reads (n q i : Nat) :
    Reads q (fun y => bit (localDecoder n q y) i) := by
  by_cases h : i < n
  · simpa only [bit_decoder n q i h] using
      (show Reads q (fun y => estimate q i y) from estimate_reads q i)
  · have out (y : Bits) : bit (localDecoder n q y) i = false := by
      unfold bit
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    simp only [out]
    exact .leaf _ _

private theorem localDecoder_correct {n q : Nat} {x : Bits} (hx : x.length = n) :
    localDecoder n q (diff x) = x ↔
      ∀ j, j < (n+q)/(2*q+1) → bit x (center q j) = false := by
  constructor
  · intro h j hj
    have he := bit_decoder n q _ ((center_lt n q j).mpr hj) (diff x)
    rw [h, estimate_diff, center_div, Bool.xor_self] at he
    exact he
  · intro h
    apply List.ext_getElem (by simp [hx])
    intro i hi hx'
    have hcenter : bit x (center q (i / (2*q+1))) = false := by
      by_cases hlt : center q (i / (2*q+1)) < n
      · exact h _ ((center_lt _ _ _).mp hlt)
      · unfold bit
        rw [List.getElem?_eq_none (by omega)]
        rfl
    have he := bit_decoder n q i (by omega) (diff x)
    rw [estimate_diff, hcenter, Bool.xor_false] at he
    simpa only [bit, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hx',
      Option.getD_some] using he

/-- Requiring the in-range centers with indices in [a,b) to vanish. -/
private def zeros (q a b : Nat) (x : Bits) : Bool :=
  decide (∀ j, j < b → a ≤ j → bit x (center q j) = false)

private theorem count_centers (n q a b : Nat) (hab : a ≤ b)
    (hb : b ≤ (n+q)/(2*q+1)) :
    2 ^ (b-a) * ((words n).filter (zeros q a b)).length = 2 ^ n := by
  generalize hk : b-a = k
  induction k generalizing a with
  | zero =>
    have : a = b := by omega
    subst a
    have hzero : ∀ x, zeros q b b x = true := by
      intro x
      apply decide_eq_true
      intro j hj hj'
      omega
    rw [List.filter_eq_self.mpr (fun x _ => hzero x)]
    simp
  | succ k ih =>
    let xs := (words n).filter (zeros q (a+1) b)
    let c := center q a
    have hc : c < n := (center_lt n q a).mpr (by omega)
    have hd : xs.Nodup := (words_nodup n).sublist List.filter_sublist
    have step (x : Bits) (hx : x ∈ xs) :
        flip (c+1) x ∈ xs ∧ bit (flip (c+1) x) c = !(bit x c) := by
      obtain ⟨hlen, hz⟩ := List.mem_filter.mp hx
      have hx' := mem_words.mp hlen
      have hx'' : c+1 ≤ x.length := by omega
      refine ⟨List.mem_filter.mpr ⟨by simpa using hx', ?_⟩, by simp [bit_flip _ _ _ hx'']⟩
      unfold zeros at *
      apply decide_eq_true
      intro j hj ha
      have hmul := Nat.mul_le_mul_left (2*q+1) ha
      rw [Nat.mul_succ] at hmul
      have hj' : ¬ center q j < c+1 := by unfold center c; unfold center; omega
      rw [bit_flip _ _ _ hx'', if_neg hj']
      exact of_decide_eq_true hz j hj ha
    have bal : Balanced (fun x => bit x c) xs := by
      apply Nat.le_antisymm
      · exact flip_le xs hd (c+1) (fun x hx => (step x hx).1) _ (fun x hx => (step x hx).2)
      · simpa only [Bool.not_not] using flip_le xs hd (c+1) (fun x hx => (step x hx).1)
          (fun x => !(bit x c)) (by intro x hx; simp only [(step x hx).2])
    have slice : (words n).filter (zeros q a b) = xs.filter (fun x => !(bit x c)) := by
      unfold xs
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      simp only [zeros, decide_eq_true_eq, Bool.and_eq_true,
        Bool.not_eq_true, Bool.not_eq_true']
      constructor
      · intro h
        exact ⟨h a (by omega) (by omega), fun j hj ha => h j hj (by omega)⟩
      · rintro ⟨hz,hs⟩ j hj ha
        rcases Nat.eq_or_lt_of_le ha with rfl | ha
        · exact hz
        · exact hs j hj ha
    rw [slice, Nat.pow_succ, Nat.mul_assoc, bal.half]
    exact ih (a+1) (by omega) (by omega)

/-- The local decoder succeeds on exactly one word in two per in-range center. -/
theorem localDecoder_count (n q : Nat) :
    2 ^ ((n+q)/(2*q+1)) *
      ((words n).filter (fun x => decide (localDecoder n q (diff x) = x))).length = 2 ^ n := by
  let b := (n+q)/(2*q+1)
  have he : (words n).filter (fun x => decide (localDecoder n q (diff x) = x)) =
      (words n).filter (zeros q 0 b) := by
    apply List.filter_congr
    intro x hx
    apply Bool.eq_iff_iff.mpr
    simp only [zeros, decide_eq_true_eq, localDecoder_correct (mem_words.mp hx),
      Nat.zero_le, true_implies, b]
  rw [he]
  exact count_centers n q 0 b (Nat.zero_le _) (Nat.le_refl _)

/-- Matching achievability for the adaptive query upper bound. The witness
    actually uses fixed (nonadaptive) queries, separately for each output bit. -/
theorem sharp (n q : Nat) :
    ∃ A : Bits → Bits, (∀ i, Reads q (fun y => bit (A y) i)) ∧
      2 ^ ((n+q)/(2*q+1)) * ((words n).filter (fun x => decide (A (diff x) = x))).length =
        2 ^ n :=
  ⟨localDecoder n q, localDecoder_reads n q, localDecoder_count n q⟩

end OWF
