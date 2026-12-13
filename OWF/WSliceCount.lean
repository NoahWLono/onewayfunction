import OWF.UCount
import OWF.WProduct
import OWF.WRepeat

namespace OWF.Amp

/-- Joint indicator for a successful inversion and a designated subset of inputs. -/
private def restricted (g : Bits → Bits) (A : Attack) (n : Nat) (p : Bits → Bool)
    (z r : Bits) : Nat :=
  if wins g A n r (g z) && p z then 1 else 0

private theorem restricted_pad (g : Bits → Bits) (A : Attack) (k n c : Nat)
    (p : Bits → Bool) :
    2 ^ c * W (coins k n) (fun r =>
      ((words n).filter (fun z => wins g A n r (g z) && p z)).length) =
    W n (fun z => W (coins k n) (fun r => W c (fun _ => restricted g A n p z r))) := by
  have e :
      W (coins k n) (fun r => ((words n).filter (fun z => wins g A n r (g z) && p z)).length) =
      W n (fun z => W (coins k n) (restricted g A n p z)) := by
    rw [W_swap n]
    simp only [W, restricted, sum_map_indicator]
  rw [← W_const, e, W_swap c n (fun _ z => W (coins k n) (restricted g A n p z))]
  congr 1
  funext z
  exact W_swap c (coins k n) (fun _ => restricted g A n p z)

private theorem restricted_transfer (f g : Bits → Bits) (A B : Attack)
    (k l n m i b c : Nat) (bad : Bits → Bool)
    (hn : n = m*i + m + b) (hl : coins l m = m*i + b + coins k n + c)
    (h : ∀ x u v r s : Bits, x.length=m → u.length=m*i → v.length=b →
      r.length=coins k n → s.length=c →
      wins g A n r (g (u ++ x ++ v)) = true →
      wins f B m (u ++ v ++ r ++ s) (f x) = true) :
    2 ^ c * W (coins k n) (fun r =>
      ((words n).filter (fun z => wins g A n r (g z) && bad (block m i z))).length) ≤
      W m (fun x => W (coins l m) (restricted f B m bad x)) := by
  rw [restricted_pad g A k n c (fun z => bad (block m i z))]
  rw [W_swap m (coins l m) (restricted f B m bad)]
  conv =>
    lhs
    arg 1
    rw [hn, Nat.add_assoc]
  rw [hl, Nat.add_assoc (m*i), Nat.add_assoc (m*i), W_split (m*i), W_split (m*i)]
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
  simp only [restricted, ← List.append_assoc, block_middle hu hx, Bool.and_eq_true]
  split
  · next hw =>
    rw [if_pos ⟨h x u v r s hx hu hv hr hs hw.1, hw.2⟩]
    exact Nat.le_refl _
  · exact Nat.zero_le _

private theorem mul_W (a n : Nat) (f : Bits → Nat) :
    a * W n f = W n (fun x => a * f x) := by
  unfold W
  induction words n <;> simp [*, Nat.mul_add]

private theorem restricted_trials (f : Bits → Bits) (B : Attack) (l m R : Nat)
    (bad : Bits → Bool)
    (hb : ∀ x : Bits, x.length = m → bad x = true →
      R * (2^coins l m - failures f B l m x) ≤ 2^coins l m) :
    R * W m (fun x => W (coins l m) (restricted f B m bad x)) ≤ trials l m := by
  rw [mul_W, trials, Nat.mul_comm, ← W_const]
  apply W_mono
  intro x hx
  by_cases hbad : bad x = true
  · have hpart := List.length_eq_countP_add_countP
      (l := words (coins l m)) (fun r => wins f B m r (f x))
    simp only [words_length, List.countP_eq_length_filter, Bool.not_eq_true,
      decide_eq_false_iff_not, Bool.decide_eq_false] at hpart
    have hsum :
        W (coins l m) (restricted f B m bad x) = 2 ^ coins l m - failures f B l m x := by
      unfold W failures restricted
      simp only [hbad, Bool.and_true, sum_map_indicator]
      omega
    rw [hsum]
    exact hb x hx hbad
  · unfold W restricted
    simp [hbad, List.map_const', List.sum_replicate_nat]

/-- A successful product inversion whose i-th block is individually hard
has probability at most 1/R when R is positive. This allows repeated input values
and uses every random tape with its exact multiplicity. -/
theorem rare_slice (f g : Bits → Bits) (A B : Attack) (k l n m i b c R : Nat)
    (bad : Bits → Bool) (hn : n = m*i + m + b)
    (hl : coins l m = m*i + b + coins k n + c)
    (hb : ∀ x : Bits, x.length = m → bad x = true →
      R * (2^coins l m - failures f B l m x) ≤ 2^coins l m)
    (h : ∀ x u v r s : Bits, x.length=m → u.length=m*i → v.length=b →
      r.length=coins k n → s.length=c →
      wins g A n r (g (u ++ x ++ v)) = true →
      wins f B m (u ++ v ++ r ++ s) (f x) = true) :
    R * W (coins k n) (fun r =>
      ((words n).filter (fun z => wins g A n r (g z) && bad (block m i z))).length) ≤
      trials k n := by
  have htrials : trials l m = 2^c * trials k n := by
    unfold trials
    simp only [← Nat.pow_add]
    congr 1
    omega
  apply Nat.le_of_mul_le_mul_left (c := 2^c) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm, ← htrials]
  exact Nat.le_trans (Nat.mul_le_mul_left _
    (restricted_transfer f g A B k l n m i b c bad hn hl h))
    (restricted_trials f B l m R bad hb)

end OWF.Amp
