import OWF.BitGame

namespace OWF.BitGame

private theorem W_ext (b : Nat) {p q : Bits → Nat}
    (h : ∀ x, x.length = b → p x = q x) : W b p = W b q := by
  unfold W
  exact congrArg List.sum (List.map_congr_left (fun x hx => h x (mem_words.mp hx)))

private theorem W_add (b : Nat) (p q : Bits → Nat) :
    W b (fun r => p r + q r) = W b p + W b q :=
  sum_map_add (words b) p q

private theorem W_left (b c : Nat) (p : Bits → Nat) :
    W b (fun r => c * p r) = c * W b p := by
  unfold W
  induction words b <;> simp [*, Nat.mul_add]

private theorem W_right (b c : Nat) (p : Bits → Nat) :
    W b (fun r => p r * c) = W b p * c := by
  unfold W
  induction words b <;> simp [*, Nat.add_mul]

/-- Count acceptances with i original bits followed by t generated bits. -/
private def mixed (f : Bits → Bits) (B : Bits → Bits → Bool)
    (n b : Nat) (P : IL.Event) (i t : Nat) :=
  W n (fun x => W (b*t) (fun r =>
    if P (f x) (chain B b (f x) (x.take i) r t) then 1 else 0))

/-- Hold the later tape fixed. A test of the entire sequence is then an
event of the public view and the one bit currently under comparison. -/
private def suffixTest (B : Bits → Bits → Bool) (b t : Nat) (P : IL.Event)
    (r : Bits) : Event := fun z a =>
  P (fstB z) (chain B b (fstB z) (sndB z ++ [a]) r t)

private theorem from_actual (f : Bits → Bits) (B : Bits → Bits → Bool)
    (n b i t : Nat) (P : IL.Event) (hi : i < n) :
    W (b*t) (fun r => actual (view f i) (fun x => bit x i) n (suffixTest B b t P r)) =
      mixed f B n b P (i+1) t := by
  unfold actual mixed
  rw [W_swap (b*t) n]
  apply W_ext
  intro x hx
  have h : i < x.length := by omega
  simp only [suffixTest, view, fstB_joinB, sndB_joinB, bit, List.getElem?_eq_getElem h,
    Option.getD_some, List.take_append_getElem h]

private theorem from_pretend (f : Bits → Bits) (B : Bits → Bits → Bool)
    (n b i t : Nat) (P : IL.Event) :
    W (b*t) (fun r => pretend (view f i) n b B (suffixTest B b t P r)) =
      mixed f B n b P i (t+1) := by
  unfold pretend mixed
  rw [W_swap (b*t) n, Nat.mul_succ b t, Nat.add_comm (b*t) b]
  apply W_ext
  intro x _
  rw [W_swap (b*t) b, W_split b (b*t)]
  apply W_ext
  intro u hu
  have first (r : Bits) : (u ++ r).take b = u := by rw [← hu, List.take_left]
  have rest (r : Bits) : (u ++ r).drop b = r := by rw [← hu, List.drop_left]
  simp only [suffixTest, view, fstB_joinB, sndB_joinB, chain, first, rest]

private theorem one_step (f : Bits → Bits) (B : Bits → Bits → Bool)
    (n b D i t : Nat) (P : IL.Event) (hi : i < n)
    (hc : close (view f i) (fun x => bit x i) n b B D) :
    D * (mixed f B n b P (i+1) t * 2^b) ≤
      D * mixed f B n b P i (t+1) + 2^n * 2^(b*(t+1)) := by
  have h := W_mono (b*t)
    (f := fun r => D * (actual (view f i) (fun x => bit x i) n (suffixTest B b t P r) * 2^b))
    (g := fun r => D * pretend (view f i) n b B (suffixTest B b t P r) + 2^n * 2^b)
    (fun r _ => hc (suffixTest B b t P r))
  rw [W_left, W_right, from_actual f B n b i t P hi, W_add, W_left,
      from_pretend, W_const, Nat.mul_left_comm (2^(b*t)) (2^n),
      ← Nat.pow_add, ← Nat.mul_succ] at h
  exact h

/-- Replacing the n bits from right to left incurs a total additive error
at most n/D in event probability whenever D is positive. -/
theorem hybrid (f : Bits → Bits) (B : Bits → Bits → Bool) (n b D : Nat)
    (hc : ∀ i : Nat, i < n → close (view f i) (fun x => bit x i) n b B D)
    (P : IL.Event) :
    D * (IL.real f n P * 2^(b*n)) ≤
      D * W n (fun x => W (b*n) (fun r =>
        if P (f x) (chain B b (f x) [] r n) then 1 else 0)) + n * (2^n * 2^(b*n)) := by
  have init : mixed f B n b P n 0 = IL.real f n P := by
    unfold mixed IL.real
    apply W_ext
    intro x hx
    have he : x.take n = x := by rw [← hx, List.take_length]
    simp [chain, he, W_const]
  have inv (t i : Nat) (h : i+t = n) :
      D * (IL.real f n P * 2^(b*t)) ≤
        D * mixed f B n b P i t + t * (2^n * 2^(b*t)) := by
    induction t generalizing i with
    | zero => simp [show i = n by omega, init]
    | succ t ih =>
      have hi : i < n := by omega
      have hstep := one_step f B n b D i t P hi (hc i hi)
      have prev := Nat.mul_le_mul_right (2^b) (ih (i+1) (by omega))
      rw [Nat.mul_assoc D, Nat.mul_assoc (IL.real f n P), ← Nat.pow_add,
        ← Nat.mul_succ, Nat.add_mul, Nat.mul_assoc D, Nat.mul_assoc t,
        Nat.mul_assoc (2^n), ← Nat.pow_add, ← Nat.mul_succ] at prev
      rw [Nat.succ_mul t]
      apply Nat.le_trans prev
      rw [Nat.add_comm (t * _), ← Nat.add_assoc]
      exact Nat.add_le_add_right hstep _
  simpa only [mixed, List.take_zero] using inv n 0 (Nat.zero_add _)

end OWF.BitGame
