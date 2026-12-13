import OWF.LinearHash
import OWF.Counting

namespace OWF.IP
open IL

/-- The sign character of a binary sum. -/
def χ (b : Bool) : Int := if b then -1 else 1

theorem square_chi (b : Bool) : χ b * χ b = 1 := by
  cases b <;> decide

theorem chi_xor (a b : Bool) : χ (a ^^ b) = χ a * χ b := by
  cases a <;> cases b <;> decide

private theorem add_sum (xs : List Bits) (f g : Bits → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem paired (n : Nat) (f : Bits → Int) :
    ((words (n+1)).map f).sum =
      ((words n).map (fun y => f (false :: y) + f (true :: y))).sum := by
  have app (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs <;> simp [*, Int.add_assoc]
  simp only [words, List.map_append, List.map_map, Function.comp_def, app, add_sum]

private theorem first_bit (a b : Bool) (x z y : Bits) :
    χ (dot (a::x) (false::y)) * χ (dot (b::z) (false::y)) +
    χ (dot (a::x) (true::y)) * χ (dot (b::z) (true::y)) =
      if a = b then χ (dot x y) * χ (dot z y) + χ (dot x y) * χ (dot z y) else 0 := by
  simp only [dot]
  cases a <;> cases b <;> cases dot x y <;> cases dot z y <;> decide

/-- Distinct binary linear characters have zero correlation under the
    uniform distribution. The diagonal sum is the number of words. -/
theorem orthogonal (n : Nat) (x z : Bits) (hx : x.length = n) (hz : z.length = n) :
    (((words n).map (fun y => χ (dot x y) * χ (dot z y))).sum : Int) =
      if x = z then (2 : Int)^n else 0 := by
  induction n generalizing x z with
  | zero =>
    have ex := List.length_eq_zero_iff.mp hx
    have ez := List.length_eq_zero_iff.mp hz
    subst x z
    decide
  | succ n ih =>
    cases x with
    | nil => contradiction
    | cons a x =>
      cases z with
      | nil => contradiction
      | cons b z =>
        have ht := ih x z (by simpa using hx) (by simpa using hz)
        rw [paired]
        by_cases he : a = b
        · simp only [first_bit, he, ↓reduceIte, add_sum, ht, List.cons.injEq, true_and]
          rw [Int.pow_succ]
          split <;> omega
        · have zero (ys : List Bits) : (ys.map (fun _ => (0 : Int))).sum = 0 := by
            induction ys <;> simp [*]
          simp only [first_bit, he, ↓reduceIte, zero, List.cons.injEq, false_and]

end OWF.IP
