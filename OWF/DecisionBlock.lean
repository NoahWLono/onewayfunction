import OWF.DecisionEquiv

namespace OWF.DecisionGame
open BitGame

/-- Fixing the bits on either side leaves just one occurrence of the
    encoded block. The targeted bit is determined by the public view. -/
def Block (f e : Bits → Bits) (m j t : Nat) : Prop :=
  j+t ≤ m ∧ (∃ D : Bits → Bool, ∀ z : Bits, z.length = m → D (view f j z) = bit z j) ∧
  ∀ u v w : Bits, u.length = j → u.length+t+v.length = m →
    ∃ a b : Bits, ∀ x : Bits, x.length = t →
      joinB (joinB (codeAt j) (view f j (u++x++v))) w = a ++ e x ++ b

private theorem scale (n : Nat) (F : Bits → Nat) :
    4 * W n F = W n (fun r => 4 * F r) := by
  unfold W
  induction words n <;> simp [*,Nat.mul_add]

private theorem freeze {m t j : Nat} (hf : j+t ≤ m) (F : Bits → Nat)
    (h : ∀ u v : Bits, u.length = j → u.length+t+v.length = m →
      4 * W t (fun x => F (u++x++v)) ≤ 3 * 2^t) :
    4 * W m F ≤ 3 * 2^m := by
  let d := m-(j+t)
  have he : m = j+(t+d) := by unfold d; omega
  rw [he,W_split,scale,Nat.pow_add,Nat.mul_left_comm,← W_const]
  apply W_mono
  intro u hu
  rw [W_split,W_swap,scale,Nat.pow_add,Nat.mul_comm (2^t),Nat.mul_left_comm,← W_const]
  apply W_mono
  intro v hv
  simpa only [List.append_assoc] using h u v hu (by omega)

private def via (A : Bits → Bits → Bool) : Test :=
  fun p => fraction A p.1.length p.2.1 p.2.2

private theorem contradict {s T m : Nat} (hT : 0 < T) (hm : 8 ≤ m)
    (ha : 4*s ≤ 3*T) (hb : m^2*T ≤ m^2*s + T) : False := by
  have h4 : 4 < m^2 := Nat.lt_of_lt_of_le (by decide : 4 < 8^2) (Nat.pow_le_pow_left hm 2)
  have hs := Nat.mul_le_mul_left (m^2) ha
  rw [Nat.mul_left_comm,Nat.mul_left_comm (m^2) 3] at hs
  have := Nat.mul_lt_mul_of_pos_right h4 hT
  omega

/-- Transfer a bounded advantage in a single isolated block to the full
    prediction game. The classifier may use any finite amount of randomness. -/
theorem block_gap {f e : Bits → Bits} {m n N j t b : Nat}
    (hm : 8 ≤ m) (hmn : m^2 ≤ n) (hnm : n < (m+1)^2)
    (hn : 4 ≤ n) (hlo : n^2 ≤ N) (hhi : N < (n+1)^2) (hsize : 8*n^5 ≤ 2^n)
    (hw : Block f e m j t) (ht : 0 < t)
    {A : Bits → Bits → Bool} (ha : ∀ r : Bits, r.length = b → ∀ a c : Bits,
      4 * W t (fun x => if A (a ++ e x ++ c) r = bit x 0 then 1 else 0) ≤ 3 * 2^t) :
    ¬competitive (exampleView f) exampleLabel N b A (N^6) := by
  intro hc
  have hb : close (publicView f) secret n (n+b)
      (fun y r => via A (unary n,y,r)) (n^4) := by
    simp only [via,unary_length]
    exact calibrate hn hlo hhi hsize hc
  obtain ⟨hfit,⟨D,hD⟩,he⟩ := hw
  let P := fun y v => decide (v = D y)
  have hg := transfer_bits (i := j) hm hmn hnm (by omega) hb P
  have full : actual (view f j) (fun x => bit x j) m P = 2^m := by
    unfold actual
    rw [← Nat.mul_one (2^m),← W_const]
    exact congrArg List.sum (List.map_congr_left fun x hx => by simp [P,hD x (mem_words.mp hx)])
  rw [full] at hg
  apply contradict (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hm _ hg
  rw [pretend,W_swap,scale,Nat.mul_comm (2^m),Nat.mul_left_comm,← W_const]
  apply W_mono
  intro r hr
  apply freeze hfit
  intro u v hu hv
  obtain ⟨a,c,h⟩ := he u v (r.take n) hu hv
  apply Nat.le_trans _ (ha (r.drop n) (by simp [hr]; omega) a c)
  apply Nat.mul_le_mul_left
  apply W_mono
  intro x hx
  have hlen : (u++x++v).length = m := by simp [hx]; omega
  have hj : (sndB (view f j (u++x++v))).length = j := by simp [view,hlen]; omega
  have hbit : bit (u++x++v) j = bit x 0 := by
    rw [List.append_assoc,bit,List.getElem?_append_right (by omega),hu,Nat.sub_self,
      List.getElem?_append_left (by omega)]
    rfl
  simp only [P,hD _ hlen,decide_eq_true_eq,hbit,nextBit,via,fraction,unary_length,hj,h x hx,Nat.le_refl]

end OWF.DecisionGame
