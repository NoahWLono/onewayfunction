import OWF.DecisionGame

namespace OWF.DecisionGame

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

private def delta (x y : Nat) := (x-y)+(y-x)

private def agree (B H : Nat) (L : Bool) := if L then H else B-H

private theorem square (x y : Nat) : delta x y ^ 2 + 2*(x*y) = x^2 + y^2 := by
  rcases Nat.le_total x y with h | h
  · have e : y = x + delta x y := by unfold delta; omega
    generalize delta x y = d at e ⊢
    subst y
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm d x]
    omega
  · have e : x = y + delta x y := by unfold delta; omega
    generalize delta x y = d at e ⊢
    subst x
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm d y]
    omega

private theorem square_add (x y u v : Nat) :
    delta (x+u) (y+v)^2 + (2*x)*v + (2*y)*u =
      delta x y ^ 2 + delta u v ^ 2 + (2*x)*u + (2*y)*v := by
  have h := square (x+u) (y+v)
  have hx := square x y
  have hu := square u v
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.two_mul,
    Nat.mul_comm u x, Nat.mul_comm u y, Nat.mul_comm v y] at *
  omega

/-- Averaging the squared deviation over a fresh block cancels the cross
terms. Every single-block squared deviation is at most B squared. -/
private theorem step (b x y H : Nat) (u : Bits → Nat) (hH : H ≤ 2^b)
    (hu : ∀ r, u r ≤ 2^b) (he : W b u = 2^b * H) :
    W b (fun r => delta (x + u r) (y + H)^2) ≤ 2^b * (delta x y ^ 2 + (2^b)^2) := by
  have h := W_ext b (p := fun r =>
      delta (x + u r) (y+H)^2 + (2*x)*H + (2*y)*u r)
    (q := fun r => delta x y ^ 2 + delta (u r) H ^ 2 + (2*x)*u r + (2*y)*H)
    (fun r _ => square_add x y (u r) H)
  simp only [W_add, W_const, W_left, he] at h
  rw [Nat.mul_left_comm (2^b) (2*x) H, Nat.mul_left_comm (2^b) (2*y) H] at h
  have hdelta : W b (fun r => delta (u r) H ^ 2) ≤ 2^b * (2^b)^2 := by
    rw [← W_const]
    apply W_mono
    intro r _
    exact Nat.pow_le_pow_left (by have := hu r; unfold delta; omega) _
  rw [Nat.mul_add]
  omega

private theorem votes_append (A : Bits → Bool) (b : Nat) (u v : Bits)
    (t : Nat) (h : b*t ≤ u.length) : votes A b (u ++ v) t = votes A b u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ] at h
    have hb : IL.block b t (u ++ v) = IL.block b t u := by
      unfold IL.block
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
      rw [List.length_drop]
      omega
    rw [votes, votes, hb, ih (by omega)]

private theorem add_vote (A : Bits → Bool) (b t : Nat) (u v : Bits)
    (hu : u.length = b*t) (hv : v.length = b) :
    votes A b (u ++ v) (t+1) = votes A b u t + if A v then 1 else 0 := by
  have h : IL.block b t (u ++ v) = v := by
    rw [IL.block, ← hu, List.drop_left, ← hv, List.take_length]
  rw [votes, h, votes_append A b u v t (by omega)]

/-- Using independent b-bit blocks gives an unnormalized variance at most
(number of tapes) times t times the square of the single-block denominator. -/
private theorem variance (A : Bits → Bool) (b t H : Nat) (hH : H ≤ 2^b)
    (he : W b (fun r => if A r then 1 else 0) = H) :
    W (b*t) (fun s => delta (2^b * votes A b s t) (t*H)^2) ≤
      2^(b*t) * (t * (2^b)^2) := by
  induction t with
  | zero => simp [votes, delta, W_const]
  | succ t ih =>
    let u := fun v => 2^b * (if A v then 1 else 0)
    have hu : ∀ r, u r ≤ 2^b := by intro r; unfold u; split <;> simp
    have heu : W b u = 2^b * H := by unfold u; rw [W_left, he]
    rw [Nat.mul_succ b, W_split, Nat.pow_add 2 (b*t) b]
    apply Nat.le_trans (m := W (b*t) (fun r =>
      2^b * (delta (2^b * votes A b r t) (t*H)^2 + (2^b)^2)))
    · apply W_mono
      intro r hr
      apply Nat.le_trans _ (step b (2^b * votes A b r t) (t*H) H u hH hu heu)
      apply W_mono
      intro v hv
      rw [add_vote A b t r v hr hv, Nat.mul_add, Nat.succ_mul]
      exact Nat.le_refl _
    rw [W_left, W_add, W_const]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ih _))
    rw [Nat.succ_mul, Nat.mul_comm (2^(b*t)) (2^b), Nat.mul_assoc, Nat.mul_add (2^(b*t))]
    exact Nat.le_refl _

private theorem agreement (A : Bits → Bool) (b H : Nat) (L : Bool)
    (he : W b (fun r => if A r then 1 else 0) = H) :
    W b (fun r => if L = A r then 1 else 0) = agree (2^b) H L := by
  cases L with
  | true => simpa [agree] using he
  | false =>
    have h := W_ext b (p := fun r => (if false = A r then 1 else 0) +
      (if A r then 1 else 0)) (q := fun _ => 1) (fun r _ => by dsimp only; cases A r <;> decide)
    rw [W_add, W_const, Nat.mul_one, he] at h
    simp only [agree, Bool.false_eq_true, if_false]
    omega

private theorem twice_le (a b : Nat) : 2*a*b ≤ a^2+b^2 := by
  have := square a b
  rw [Nat.mul_assoc]
  omega

/-- A wrong empirical majority can sacrifice at most twice the absolute
deviation from the true vote count. The square inequality converts that
pointwise loss into a second moment. -/
private theorem point (B H t D v : Nat) (L : Bool) (hH : H ≤ B) :
    (2*B*t*t) * (D * agree B H L) ≤
      (2*B*t*t) * (D * agree B H (decide (t ≤ 2*v))) +
      (4*D^2) * (delta (B*v) (t*H))^2 + (B*t)^2 := by
  let w := delta (B*v) (t*H)
  let M := decide (t ≤ 2*v)
  have hp : t * agree B H L ≤ t * agree B H M + 2*w := by
    have h₀ := Nat.mul_le_mul_left t hH
    by_cases he : t ≤ 2*v
    · have hm := Nat.mul_le_mul_right B he
      rw [Nat.mul_assoc, Nat.mul_comm v B] at hm
      cases L <;> simp only [M, agree, he, decide_true, Bool.false_eq_true,
        ↓reduceIte, Nat.mul_sub, w, delta] <;> omega
    · have hm := Nat.mul_le_mul_right B (Nat.le_of_not_ge he)
      rw [Nat.mul_assoc, Nat.mul_comm v B] at hm
      cases L <;> simp only [M, agree, he, decide_false, Bool.false_eq_true,
        ↓reduceIte, Nat.mul_sub, w, delta] <;> omega
  have hs := twice_le (2*D*w) (B*t)
  rw [Nat.mul_pow, Nat.mul_pow, show (2:Nat)^2 = 4 by decide] at hs
  calc
    _ = (2*B*t*D) * (t * agree B H L) := by ac_rfl
    _ ≤ (2*B*t*D) * (t * agree B H M + 2*w) := Nat.mul_le_mul_left _ hp
    _ = (2*B*t*t) * (D * agree B H M) + 2*(2*D*w)*(B*t) := by
      rw [Nat.mul_add]; ac_rfl
    _ ≤ _ := by rw [Nat.add_assoc]; exact Nat.add_le_add_left hs _

private theorem error_bound (B T t D V : Nat)
    (ht : 4*D^2 ≤ t) (hv : V ≤ T * (t * B^2)) :
    (4*D^2) * V + T * (B*t)^2 ≤ (2*B*t*t) * (B*T) := by
  calc
    _ ≤ t * (T * (t * B^2)) + T * (B*t)^2 :=
      Nat.add_le_add_right (Nat.mul_le_mul ht hv) _
    _ = T * (B*t)^2 + T * (B*t)^2 := by simp only [Nat.pow_two]; ac_rfl
    _ = _ := by rw [← Nat.two_mul, Nat.pow_two]; ac_rfl

/-- Given an independent test tape, the majority of t trials loses at most
1/D in agreement probability against either fixed label when D is positive
and t is at least 4D². The proof counts all tapes exactly. -/
theorem majority_bound (A : Bits → Bool) (b t D : Nat) (L : Bool) (ht : 4*D^2 ≤ t) :
    D * (W b (fun r => if L = A r then 1 else 0) * 2^(b*t)) ≤
      D * W b (fun r => W (b*t) (fun s =>
        if majority A b t s = A r then 1 else 0)) + 2^b * 2^(b*t) := by
  by_cases hz : D = 0
  · simp [hz]
  have ht' : 0 < t := Nat.lt_of_lt_of_le
    (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pos_of_ne_zero hz))) ht
  let H := W b (fun r => if A r then 1 else 0)
  have hH : H ≤ 2^b := by
    unfold H W
    rw [sum_map_indicator]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (words_length b))
  let C := 2 * 2^b * t * t
  have hc : 0 < C := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) ht') ht'
  have hpoint := W_mono (b*t)
    (f := fun _ => C * (D * agree (2^b) H L))
    (g := fun s => C * (D * agree (2^b) H (majority A b t s)) +
      4*D^2 * delta (2^b * votes A b s t) (t*H)^2 + (2^b*t)^2)
    (fun s _ => point (2^b) H t D (votes A b s t) L hH)
  rw [W_const, W_add, W_add, W_left, W_left, W_left, W_const, Nat.add_assoc] at hpoint
  have he := error_bound _ _ _ _ _ ht (variance A b t H hH rfl)
  rw [W_swap b (b*t), agreement A b H L rfl]
  simp only [fun s => agreement A b H (majority A b t s) rfl]
  apply Nat.le_of_mul_le_mul_left _ hc
  rw [Nat.mul_add C, Nat.mul_comm (agree (2^b) H L),
    Nat.mul_left_comm D, Nat.mul_left_comm C (2^(b*t))]
  exact Nat.le_trans hpoint (Nat.add_le_add_left he _)

end OWF.DecisionGame
