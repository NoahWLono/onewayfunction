import OWF.Basic

namespace OWF

/-- An equal number of true and false results, counting multiplicities. -/
def Balanced (p : Bits → Bool) (xs : List Bits) : Prop :=
  (xs.filter p).length = (xs.filter (fun x => !(p x))).length

/-- Pointwise sum over the two-element field. -/
def xorAll (es : List (Bits → Bool)) (x : Bits) : Bool :=
  es.foldr (fun e b => e x ^^ b) false

/-- The first marginal and the parity marginal suffice to balance the
    first bit inside the zero slice of the second bit. -/
theorem Balanced.restrict {xs : List Bits} {p q : Bits → Bool} (hp : Balanced p xs)
    (hpq : Balanced (fun x => q x ^^ p x) xs) :
    Balanced p (xs.filter (fun x => !(q x))) := by
  have count (r : Bits → Bool) :
      2 * (xs.filter (fun x => r x && !(q x))).length + (xs.filter q).length =
        (xs.filter r).length + (xs.filter (fun x => q x ^^ r x)).length := by
    clear hp hpq
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases hq : q a <;> cases hr : r a <;>
        simp [List.filter_cons, hq, hr] <;> omega
  have h₁ := count p
  have h₂ := count (fun x => !(p x))
  have parity : (fun x => q x ^^ !(p x)) = (fun x => !(q x ^^ p x)) := by
    funext x
    cases q x <;> cases p x <;> rfl
  rw [parity] at h₂
  unfold Balanced at *
  rw [List.filter_filter, List.filter_filter]
  rw [hp, hpq] at h₁
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel (h₁.trans h₂.symm))

theorem Balanced.half {xs : List Bits} {p : Bits → Bool} (h : Balanced p xs) :
    2 * (xs.filter (fun x => !(p x))).length = xs.length := by
  have partition : (xs.filter p).length + (xs.filter (fun x => !(p x))).length =
      xs.length := by
    clear h
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases ha : p a <;> simp [List.filter_cons, ha] <;> omega
  unfold Balanced at h
  omega

/-- If every nonempty parity of a list of bit errors is balanced, the
    fraction on which all errors vanish is exactly 2^(-number of bits).
    No independence assumption is needed. -/
theorem joint_uniform (es : List (Bits → Bool)) (xs : List Bits)
    (h : ∀ ss : List (Bits → Bool), ss.Sublist es → ss ≠ [] → Balanced (xorAll ss) xs) :
    2 ^ es.length * (xs.filter (fun x => es.all (fun e => !(e x)))).length = xs.length := by
  induction es generalizing xs with
  | nil => simp
  | cons e es ih =>
    have he : Balanced e xs := by
      have one : xorAll [e] = e := by funext x; simp [xorAll]
      simpa [one] using h [e] (List.Sublist.cons₂ e (List.nil_sublist es)) (by simp)
    have step := ih (xs.filter (fun x => !(e x))) (fun ss hs hn =>
      (h ss (List.Sublist.cons e hs) hn).restrict (h (e :: ss) (List.Sublist.cons₂ e hs) (by simp)))
    rw [List.filter_filter] at step
    simp only [List.length_cons, Nat.pow_succ, List.all_cons]
    rw [Nat.mul_comm _ 2, Nat.mul_assoc]
    have comm : (fun x => !e x && es.all (fun b => !b x)) =
        (fun x => es.all (fun b => !b x) && !e x) := by funext x; exact Bool.and_comm _ _
    rw [comm]
    rw [step, he.half]

end OWF
