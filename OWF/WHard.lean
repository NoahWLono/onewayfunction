import OWF.WRepeat
import OWF.WDecay

namespace OWF.Amp

/-- Every attack has failure probability at least 1/m^w eventually.
The same exponent w must work for all attacks and tape budgets. -/
def Weak (f : Bits → Bits) (w : Nat) : Prop :=
  ∀ A : Attack, Poly A → ∀ k : Nat, ∃ N, ∀ m : Nat, N ≤ m →
    trials k m ≤ m^w * W m (failures f A k m)

/-- Give every input the small contribution allowed off the bad set.
For each bad input add the full worst-case contribution as well. -/
private theorem sum_bound (xs : List Bits) (bad : Bits → Bool) (g : Bits → Nat)
    (a b : Nat) (h : ∀ x, g x ≤ b) (hg : ∀ x, bad x = false → a * g x ≤ b) :
    a * (xs.map g).sum ≤ xs.length * b +
      a * (xs.length - (xs.filter (fun x => !(bad x))).length) * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons, Nat.succ_mul]
    cases hx : bad x with
    | false =>
      simp only [List.filter_cons, hx, Bool.not_false, if_true, List.length_cons,
        Nat.succ_sub_succ]
      have := hg x hx
      omega
    | true =>
      have hle := List.length_filter_le (fun x => !(bad x)) xs
      simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, if_false]
      rw [Nat.succ_sub hle, Nat.mul_succ, Nat.add_mul]
      have := Nat.mul_le_mul_left a (h x)
      omega

/-- For each fixed attack and threshold exponent d there is a dense set
of inputs on which its conditional success probability is at most 1/m^d.
The set is allowed to depend on the attack and the tape budget. -/
theorem hard_set {f : Bits → Bits} {w : Nat} (hp : Poly f) (hf : Weak f w)
    {B : Attack} (hb : Poly B) (l d : Nat) :
    ∃ N, ∀ m : Nat, N ≤ m → ∃ bad : Bits → Bool,
      2^m ≤ 2*m^w * (2^m - ((words m).filter (fun x => !(bad x))).length) ∧
      ∀ x : Bits, x.length = m → bad x = true →
        m^d * (2^coins l m - failures f B l m x) ≤ 2^coins l m := by
  obtain ⟨A,ha,hr⟩ := repeat_attack hp hb l (d+1)
  obtain ⟨N,hN⟩ := hf A ha (l+(d+1))
  obtain ⟨M,hM⟩ := repeat_decay w d
  refine ⟨max N M, fun m hm => ?_⟩
  let bad := fun x => decide (m^d * (2^coins l m - failures f B l m x) ≤ 2^coins l m)
  refine ⟨bad, ?_, fun x _ hx => of_decide_eq_true hx⟩
  let k := l+(d+1)
  let b := 2^coins k m
  have hbpos : 0 < b := Nat.pow_pos (by decide)
  have ht (x : Bits) : failures f A k m x ≤ b := by
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (words_length _))
  have hg (x : Bits) (hx : bad x = false) : 2*m^w * failures f A k m x ≤ b := by
    have hthreshold : 2^coins l m ≤ m^d * (2^coins l m - failures f B l m x) :=
      Nat.le_of_lt (Nat.lt_of_not_ge (of_decide_eq_false hx))
    have he := hM m (by omega) _ _ (Nat.pow_pos (by decide)) hthreshold
    have heq : b = (2^coins l m)^((m+2)^(d+1)) := by
      unfold b k coins
      rw [Nat.pow_add, Nat.pow_mul]
    rw [heq]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (hr m x)) he
  have hw : b * 2^m ≤ m^w * W m (failures f A k m) := hN m (by omega)
  have hs := sum_bound (words m) bad (failures f A k m) (2*m^w) b ht hg
  rw [← W, words_length, Nat.mul_assoc 2 (m^w) (W _ _), Nat.mul_comm (2^m) b] at hs
  apply Nat.le_of_mul_le_mul_right _ hbpos
  rw [Nat.mul_comm (2^m) b]
  omega

end OWF.Amp
