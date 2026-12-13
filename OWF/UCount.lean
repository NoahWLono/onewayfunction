import OWF.Security
import OWF.Mask

namespace OWF

/-!
Exact counting for a reduction that embeds a challenge in an input slice.
All sums below are unnormalized, so unused coins contribute a factor 2^c.
-/

def W (n : Nat) (f : Bits → Nat) : Nat := ((words n).map f).sum

theorem W_const (n a : Nat) : W n (fun _ => a) = 2 ^ n * a := by
  simp [W, List.map_const', List.sum_replicate_nat]

theorem W_mono (n : Nat) {f g : Bits → Nat}
    (h : ∀ x, x.length = n → f x ≤ g x) : W n f ≤ W n g :=
  sum_map_mono _ (fun x hx => h x (mem_words.mp hx))

theorem W_swap (a b : Nat) (f : Bits → Bits → Nat) :
    W a (fun x => W b (f x)) = W b (fun y => W a (fun x => f x y)) :=
  sum_map_comm _ _ f

private theorem W_step (n : Nat) (f : Bits → Nat) :
    W (n+1) f = W n (fun x => f (false :: x)) + W n (fun x => f (true :: x)) := by
  have h (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs <;> simp [*, Nat.add_assoc]
  simp [W, words, List.map_map, Function.comp_def, h]

theorem W_split (a b : Nat) (f : Bits → Nat) :
    W (a+b) f = W a (fun x => W b (fun y => f (x ++ y))) := by
  induction a generalizing f with
  | zero => simp [W, words]
  | succ a ih =>
    rw [Nat.succ_add, W_step, W_step a, ih, ih]
    simp only [List.cons_append]

private def score (f : Bits → Bits) (A : Attack) (n : Nat) (x r : Bits) :=
  if wins f A n r (f x) then 1 else 0

private theorem W_success (f : Bits → Bits) (A : Attack) (k n : Nat) :
    successes f A k n = W n (fun x => W (coins k n) (score f A n x)) := by
  rw [W_swap]
  simp only [W, score, sum_map_indicator, successes, hits]
  rfl

private theorem W_pad (f : Bits → Bits) (A : Attack) (k n c : Nat) :
    2 ^ c * successes f A k n =
      W n (fun x => W (coins k n) (fun r => W c (fun _ => score f A n x r))) := by
  rw [← W_const, W_success]
  rw [W_swap c n (fun _ x => W (coins k n) (score f A n x))]
  congr 1
  funext x
  exact W_swap c (coins k n) (fun _ => score f A n x)

/-- The challenge is in the middle m-bit slice. The prefix, suffix and
    original attack tape come from the new tape, followed by c unused bits. -/
theorem slice_transfer (f g : Bits → Bits) (A B : Attack) (k l n m a b c : Nat)
    (hn : n = a + m + b) (hl : coins l m = a + b + coins k n + c)
    (h : ∀ x u v r s : Bits,
      x.length = m → u.length = a → v.length = b → r.length = coins k n → s.length = c →
      wins g A n r (g (u ++ x ++ v)) = true → wins f B m (u ++ v ++ r ++ s) (f x) = true) :
    2 ^ c * successes g A k n ≤ successes f B l m := by
  rw [W_pad, W_success]
  rw [W_swap m (coins l m) (score f B m)]
  conv =>
    lhs
    arg 1
    rw [hn, Nat.add_assoc]
  rw [hl, Nat.add_assoc a, Nat.add_assoc a, W_split a, W_split a]
  apply W_mono
  intro u hu
  rw [W_split m, W_swap _ m]
  apply W_mono
  intro x hx
  rw [Nat.add_assoc b, W_split b (coins k n + c)]
  apply W_mono
  intro v hv
  rw [W_split (coins k n) c]
  apply W_mono
  intro r hr
  apply W_mono
  intro s hs
  unfold score
  simp only [← List.append_assoc]
  split
  next hw => rw [if_pos (h x u v r s hx hu hv hr hs hw)]; exact Nat.le_refl _
  next => exact Nat.zero_le _

theorem slice_transfer_scaled (f g : Bits → Bits) (A B : Attack) (k l n m a b c : Nat)
    (hn : n = a + m + b) (hl : coins l m = a + b + coins k n + c)
    (h : ∀ x u v r s : Bits,
      x.length = m → u.length = a → v.length = b → r.length = coins k n → s.length = c →
      wins g A n r (g (u ++ x ++ v)) = true → wins f B m (u ++ v ++ r ++ s) (f x) = true) :
    successes g A k n * trials l m ≤ successes f B l m * trials k n := by
  have ht : trials l m = 2 ^ c * trials k n := by
    unfold trials
    simp only [← Nat.pow_add]
    congr 1
    omega
  rw [ht, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ c)]
  exact Nat.mul_le_mul_right _ (slice_transfer f g A B k l n m a b c hn hl h)

end OWF
