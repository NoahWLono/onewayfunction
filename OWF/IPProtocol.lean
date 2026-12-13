import OWF.IPTalks
import OWF.IPRectangle

namespace OWF.IP

private theorem sum_add_int (xs : List Bits) (f g : Bits → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem split_corr {n : Nat} {F G H : Bits → Bits → Int} {u : Int}
    (h : ∀ x y, F x y = G x y + H x y)
    (hG : corr n G ≤ u) (hH : corr n H ≤ u) : corr n F ≤ u*2 := by
  have he : corr n F = corr n G + corr n H := by
    simp only [corr,h,Int.add_mul,sum_add_int]
  omega

private def restrict (a : Bits → Int) (g : Bits → Bool) (v : Bool) (x : Bits) : Int :=
  if g x = v then a x else 0

private theorem restrict_bound {a : Bits → Int} (ha : ∀ x, a x * a x ≤ 1)
    (g : Bits → Bool) (v : Bool) (x : Bits) :
    restrict a g v x * restrict a g v x ≤ 1 := by
  unfold restrict
  split
  · exact ha x
  · decide

/-- The two multipliers record the local restrictions imposed along
the path so far. A message changes only its sender's multiplier. -/
private theorem filtered {q : Nat} {F : Bits → Bits → Bool} (h : Talks q F) (k : Nat)
    (a b : Bits → Int) (ha : ∀ x, a x * a x ≤ 1) (hb : ∀ y, b y * b y ≤ 1) :
    corr (2*k) (fun x y => a x * b y * χ (F x y)) ≤ (2:Int)^(q+3*k) := by
  induction h generalizing a b with
  | done v =>
    have hmul (x : Bits) : a x * χ v * (a x * χ v) ≤ 1 := by
      rw [show a x * χ v * (a x * χ v) = a x * a x * (χ v * χ v) by ac_rfl,
        square_chi,Int.mul_one]
      exact ha x
    have he (x y : Bits) : a x * b y * χ v = a x * χ v * b y := by ac_rfl
    simp only [he,Nat.zero_add]
    exact rectangle k (fun x => a x * χ v) b hmul hb
  | @alice q g P Q _ _ ih₁ ih₂ =>
    rw [Nat.succ_add,Int.pow_succ]
    apply split_corr _
      (ih₁ _ b (restrict_bound ha g true) hb)
      (ih₂ _ b (restrict_bound ha g false) hb)
    intro x y
    cases hg : g x <;> simp [restrict,hg]
  | @bob q g P Q _ _ ih₁ ih₂ =>
    rw [Nat.succ_add,Int.pow_succ]
    apply split_corr _
      (ih₁ a _ ha (restrict_bound hb g true))
      (ih₂ a _ ha (restrict_bound hb g false))
    intro x y
    cases hg : g y <;> simp [restrict,hg]

/-- Each extra bit of communication at most doubles the rectangle
estimate. The protocol can use arbitrary local computation. -/
theorem corr_bound {q : Nat} {F : Bits → Bits → Bool} (h : Talks q F) (k : Nat) :
    corr (2*k) (fun x y => χ (F x y)) ≤ (2:Int)^(q+3*k) := by
  simpa using filtered h k (fun _ => 1) (fun _ => 1)
    (fun _ => by simp) (fun _ => by simp)

end OWF.IP
