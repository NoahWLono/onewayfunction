import OWF.Poly
import OWF.Stacks
import OWF.StackMoves

namespace OWF.Stacks

/-- Consume one stack, adding one true bit to another for every bit removed. -/
private def tally (i j : Nat) : Cmd :=
  .loop i (.pop i ;;ₛ .push j true)

private theorem tally_exec (s : Regs) (i j : Nat) (hne : i ≠ j) :
    Exec (tally i j) s (put (put s i []) j (unary (s i).length ++ s j))
      (3*(s i).length+1) := by
  generalize hs : s i = xs
  induction xs generalizing s with
  | nil =>
    have he : put (put s i []) j (unary 0 ++ s j) = s := by
      funext l
      by_cases hl : l = j
      · subst l
        simp [put, unary]
      by_cases hl' : l = i
      · subst l
        simp [put, hs, hne]
      simp [put, hl, hl']
    rw [List.length_nil, he]
    exact .done hs
  | cons b xs ih =>
    let r := put s i xs
    let v := put r j (true :: s j)
    have hp : Exec (.pop i) s r 1 := by
      simpa only [hs, List.tail_cons] using Exec.pop (s := s) i
    have hq : Exec (.push j true) r v 1 := by
      have hr : r j = s j := if_neg (Ne.symm hne)
      simpa only [hr] using Exec.push (s := r) j true
    have hvi : v i = xs := by simp [v, r, put, hne]
    have hvj : v j = true :: s j := by simp [v, put]
    have he : put (put v i []) j (unary xs.length ++ v j) =
        put (put s i []) j (unary (b :: xs).length ++ s j) := by
      funext l
      by_cases hl : l = j
      · subst l
        simp [put, hvj, unary, List.replicate_succ']
      by_cases hl' : l = i <;> simp [v, r, put, hl, hl', hne]
    have hrec := ih v hvi
    rw [he] at hrec
    rw [List.length_cons, show 3 * (xs.length + 1) + 1 = 1 + 1 + (3 * xs.length + 1) + 1 by omega]
    exact .more (by rw [hs]; simp) (.seq hp hq) hrec

/-- A length operation that explicitly returns its scratch stack to empty. -/
def sizeBits : Cmd := tally 0 1 ;;ₛ tally 1 0

theorem sizeBits_spec (x : Bits) :
    Within sizeBits (x ::: empty) (unary x.length ::: empty) (100*(x.length+1)) := by
  have ha := tally_exec (x ::: [] ::: empty) 0 1 (by decide)
  have hb := tally_exec ([] ::: unary x.length ::: empty) 1 0 (by decide)
  simp only [cons_zero, cons_succ, put_zero, put_succ, List.append_nil, unary_length] at ha hb
  have he := ha.seq hb
  rw [← empty_cons] at he
  exact ⟨_, he, by omega⟩

/-- Accumulate one copy of the length of register 1 per bit of register 0.
The copy goes into register 3 and is consumed before the next iteration. -/
private def productLoop : Cmd :=
  .loop 0 (.pop 0 ;;ₛ copy 1 3 4 ;;ₛ tally 3 2)

private theorem product_spec (x y z : Bits) :
    Within productLoop (x ::: y ::: z ::: [] ::: [] ::: empty)
      ([] ::: y ::: (unary (x.length*y.length) ++ z) ::: [] ::: [] ::: empty)
      (x.length*(15*y.length+5)+1) := by
  induction x generalizing z with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, unary, List.replicate_zero,
      List.nil_append]
    exact .done rfl
  | cons b x ih =>
    have hp := Within.pop (s := (b :: x) ::: y ::: z ::: [] ::: [] ::: empty) 0
    have hc := copy_spec (x ::: y ::: z ::: [] ::: [] ::: empty) 1 3 4
      (by decide) (by decide) (by decide) rfl
    have ht := (tally_exec (x ::: y ::: z ::: y ::: [] ::: empty) 3 2 (by decide)).within
    simp only [put_zero, put_succ, cons_zero, cons_succ, List.append_nil, List.tail_cons] at hp hc ht
    have hrec := ih (unary y.length ++ z)
    have he : unary (x.length*y.length) ++ (unary y.length ++ z) =
        unary ((b :: x).length*y.length) ++ z := by
      rw [← List.append_assoc, List.length_cons, Nat.succ_mul]
      simp [unary, List.replicate_append_replicate]
    rw [he] at hrec
    have h := Within.more (i := 0) (by simp) (hp.seq (hc.seq ht)) hrec
    apply h.weaken
    rw [List.length_cons, Nat.succ_mul x.length]
    omega

def smashBits : Cmd := productLoop ;;ₛ clear 1 ;;ₛ tally 2 0

theorem smashBits_spec (x y : Bits) :
    Within smashBits (x ::: y ::: empty) (unary (x.length*y.length) ::: empty)
      (100*(x.length+1)*(y.length+1)) := by
  let a := unary (x.length*y.length)
  have hp := product_spec x y []
  have hc := clear_spec ([] ::: y ::: a ::: [] ::: [] ::: empty) 1
  have ht := (tally_exec ([] ::: [] ::: a ::: [] ::: [] ::: empty) 2 0 (by decide)).within
  simp only [a, put_zero, put_succ, cons_zero, cons_succ, List.append_nil, unary_length] at hp hc ht
  have h := hp.seq (hc.seq ht)
  simp only [← empty_cons] at h
  apply h.weaken
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  rw [Nat.mul_left_comm x.length 15 y.length]
  omega

end OWF.Stacks
