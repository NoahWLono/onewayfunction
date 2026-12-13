import OWF.KeyDefs

namespace OWF.Keys

private theorem scale (n a : Nat) (f : Bits → Nat) :
    a * W n f = W n (fun x => a * f x) := by
  unfold W
  induction words n <;> simp [*, Nat.mul_add]

private theorem term (n : Nat) (f : Bits → Nat) (x : Bits) (hx : x.length = n) :
    f x ≤ W n f := by
  have h := mem_words.mpr hx
  unfold W
  generalize words n = xs at h ⊢
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)

/-- At fixed input, any losing tape for B extends a losing tape for A. -/
private theorem losing_tapes (f g : Bits → Bits) (A B : Attack) (k l n m d : Nat)
    (x z : Bits) (hd : coins l m = coins k n + d)
    (h : ∀ r s : Bits, r.length = coins k n → wins g A n r (g z) = true →
       wins f B m (r ++ s) (f x) = true) :
    Amp.failures f B l m x ≤ 2^d * Amp.failures g A k n z := by
  unfold Amp.failures
  rw [← sum_map_indicator, ← sum_map_indicator]
  change W (coins l m) (fun r => if !wins f B m r (f x) then 1 else 0) ≤
    2^d * W (coins k n) (fun r => if !wins g A n r (g z) then 1 else 0)
  rw [hd, W_split, scale]
  apply W_mono
  intro r hr
  rw [← W_const]
  apply W_mono
  intro s _
  cases he : wins g A n r (g z) with
  | false => simp; split <;> decide
  | true => simp [h r s hr he]

/-- Select a single header, but use every trailing padding string.
The price for fixing the header is paid in the number of trials. -/
private theorem select_header (a : Bits) (f g : Bits → Nat) (m n b d : Nat)
    (hn : n = m + (2*a.length + 1 + b))
    (h : ∀ x p : Bits, x.length = m → p.length = b → f x ≤ 2^d * g (x ++ joinB a p)) :
    2^b * W m f ≤ 2^d * W n g := by
  rw [scale, scale, hn, W_split]
  apply W_mono
  intro x hx
  rw [W_split, ← W_const]
  apply Nat.le_trans _ (term _ _ (joinB a []) (by simp))
  apply W_mono
  intro p hp
  simpa only [joinB, List.append_nil] using h x p hx hp

/-- Convert multiplicities of tape extensions and input padding into a
comparison of failure probabilities with the exact header loss. -/
private theorem rescale (F G k l n m b d t : Nat)
    (hn : n = m + (t+b)) (hd : coins l m = coins k n + d)
    (h : 2^b * F ≤ 2^d * G) :
    F * trials k n ≤ 2^t * G * trials l m := by
  let T := 2^(coins k n + m + t)
  have left : trials k n = 2^b * T := by
    unfold trials T
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have right : 2^t * trials l m = 2^d * T := by
    unfold trials T
    simp only [← Nat.pow_add]
    congr 1
    omega
  calc
    F * trials k n = (2^b * F) * T := by rw [left, Nat.mul_comm (2^b) F, Nat.mul_assoc]
    _ ≤ (2^d * G) * T := Nat.mul_le_mul_right _ h
    _ = G * (2^d * T) := by rw [Nat.mul_comm (2^d) G, Nat.mul_assoc]
    _ = 2^t * G * trials l m := by rw [← right, ← Nat.mul_assoc, Nat.mul_comm G]

/-- If every inversion of a packed instance transfers to the keyed row,
the row's failure probability is bounded by the packed failure probability
times the number of possible headers of this fixed length. -/
theorem failure_bound (F : Bits × Bits → Bits) (A : Attack) (B : KeyAttack)
    (k l n m : Nat) (a : Bits) (hfit : m + (2*a.length+1) ≤ n)
    (htape : coins k n ≤ coins l m)
    (h : ∀ x p r s : Bits, x.length = m → (x ++ joinB a p).length = n →
      r.length = coins k n → wins (packed F) A n r (packed F (x ++ joinB a p)) = true →
      wins (row F a) (applyKey B a) m (r++s) (row F a x) = true) :
    W m (Amp.failures (row F a) (applyKey B a) l m) * trials k n ≤
      2^(2*a.length+1) * W n (Amp.failures (packed F) A k n) * trials l m := by
  let b := n - (m + (2*a.length + 1))
  let d := coins l m - coins k n
  have hn : n = m + (2*a.length + 1 + b) := by unfold b; omega
  have hd : coins l m = coins k n + d := by unfold d; omega
  apply rescale _ _ k l n m b d _ hn hd
  apply select_header a _ _ m n b d hn
  intro x p hx hp
  have hz : (x ++ joinB a p).length = n := by
    rw [List.length_append, joinB_length, hx, hp]
    exact hn.symm
  exact losing_tapes (row F a) (packed F) A (applyKey B a) k l n m d x (x ++ joinB a p)
    hd (fun r s => h x p r s hx hz)

end OWF.Keys
