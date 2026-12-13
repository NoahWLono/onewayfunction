import OWF.DecisionParity
import OWF.DecisionEmbed

namespace OWF.DecisionGame
open BitGame

/-- On a selected block, the classifier sees exactly one copy of the
    adjacent differences, surrounded by data independent of that block. -/
def Window (f : Bits → Bits) (m j t : Nat) : Prop :=
  j+t ≤ m ∧ (∃ D : Bits → Bool, ∀ z : Bits, z.length = m → D (view f j z) = bit z j) ∧
  ∀ u v w : Bits, u.length = j → u.length+t+v.length = m →
    ∃ a b : Bits, ∀ x : Bits, x.length = t →
      joinB (joinB (codeAt j) (view f j (u++x++v))) w = a ++ diff x ++ b

private theorem wc (b : Nat) {F G : Bits → Nat}
    (he : ∀ r : Bits, r.length = b → F r = G r) : W b F = W b G :=
  Nat.le_antisymm (W_mono b (fun r hr => Nat.le_of_eq (he r hr)))
    (W_mono b (fun r hr => Nat.le_of_eq (he r hr).symm))

private theorem twice (b : Nat) (F : Bits → Nat) :
    2 * W b F = W b (fun r => 2 * F r) := by
  unfold W
  induction words b <;> simp [*,Nat.mul_add]

private theorem window_half {f : Bits → Bits} {m j t q : Nat} (hw : Window f m j t)
    {G : Bits → Bool} (hg : Reads q G) (ht : q < t) (w : Bits) :
    2 * W m (fun z => if G (joinB (joinB (codeAt j) (view f j z)) w) = bit z j
      then 1 else 0) = 2^m := by
  let F := fun z => if G (joinB (joinB (codeAt j) (view f j z)) w) = bit z j
      then 1 else 0
  let d := m-(j+t)
  have he : m = j+(t+d) := by have := hw.1; unfold d; omega
  have step (u v : Bits) (hu : u.length = j) (hv : v.length = d) :
      2 * W t (fun x => F (u++(x++v))) = 2^t := by
    obtain ⟨a,b,h⟩ := hw.2.2 u v w hu (by omega)
    apply Eq.trans _ (wrapped_hits hg ht a b)
    apply congrArg (2*·)
    apply wc
    intro x hx
    have hbit : bit (u++(x++v)) j = bit x 0 := by
      rw [bit, List.getElem?_append_right (by omega),hu,Nat.sub_self,
        List.getElem?_append_left (by omega)]
      rfl
    unfold F; rw [hbit,← List.append_assoc,h x hx]
  change 2 * W m F = _
  rw [he,W_split,twice,Nat.pow_add,← W_const]
  apply wc
  intro u hu
  rw [W_split,W_swap,twice,Nat.pow_add,Nat.mul_comm,← W_const]
  exact wc _ (fun v hv => step u v hu hv)

private def thresholdBit (A : Bits → Bits → Bool) : Test :=
  fun p => fraction A p.1.length p.2.1 p.2.2

private theorem wrong_half {f : Bits → Bits} {m j t q n b : Nat} (hw : Window f m j t)
    {A : Bits → Bits → Bool} (ha : ∀ r : Bits, r.length = b → Reads q (fun y => A y r))
    (ht : q < t) :
    2 * W m (fun z => W (n+b) (fun r =>
      if nextBit (thresholdBit A) n (view f j z) r = bit z j then 1 else 0)) = 2^m * 2^(n+b) := by
  rw [W_swap,twice,Nat.mul_comm,← W_const]
  apply wc
  intro r hr
  have h := window_half hw (ha (r.drop n) (by simp [hr]; omega)) ht (r.take n)
  refine Eq.trans ?_ h
  apply congrArg (2*·)
  apply wc
  intro z hz
  have hj : (sndB (view f j z)).length = j := by
    have := hw.1
    simp [view,hz]; omega
  simp only [nextBit,thresholdBit,fraction,unary_length,hj]

/-- The lower bound allows unbounded computation between adaptive probes
    and an unrelated decision tree at every length and random tape. -/
theorem local_gap {f : Bits → Bits} {m n N j t q b : Nat}
    (hm : 8 ≤ m) (hmn : m^2 ≤ n) (hnm : n < (m+1)^2)
    (hn : 4 ≤ n) (hlo : n^2 ≤ N) (hhi : N < (n+1)^2) (hsize : 8*n^5 ≤ 2^n)
    (hw : Window f m j t) (ht : q < t)
    {A : Bits → Bits → Bool} (ha : ∀ r : Bits, r.length = b → Reads q (fun y => A y r)) :
    ¬competitive (exampleView f) exampleLabel N b A (N^6) := by
  intro hc
  have hb : close (publicView f) secret n (n+b)
      (fun y r => thresholdBit A (unary n,y,r)) (n^4) := by
    simp only [thresholdBit,unary_length]
    exact calibrate hn hlo hhi hsize hc
  have hj := hw.1
  obtain ⟨D,hD⟩ := hw.2.1
  let P := fun y v => decide (v = D y)
  have hg := transfer_bits (i := j) hm hmn hnm (by omega) hb P
  have full : actual (view f j) (fun x => bit x j) m P = 2^m := by
    unfold actual
    rw [← Nat.mul_one (2^m),← W_const]
    exact wc _ (fun x hx => by simp [P,hD x hx])
  have half : 2 * pretend (view f j) m (n+b) (nextBit (thresholdBit A) n) P =
      2^m * 2^(n+b) := by
    refine Eq.trans ?_ (wrong_half (n := n) hw ha ht)
    apply congrArg (2*·)
    exact wc _ (fun z hz => by simp [P,hD z hz])
  rw [full,← half] at hg
  have hpos : 0 < 2^m * 2^(n+b) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hmul := Nat.mul_lt_mul_of_pos_right (show 2 < m^2 from by
      have : 8^2 ≤ m^2 := Nat.pow_le_pow_left hm _; omega)
    (show 0 < pretend (view f j) m (n+b) (nextBit (thresholdBit A) n) P by omega)
  rw [Nat.mul_left_comm] at hg
  omega

theorem diff_window (m : Nat) : Window diff m 0 m := by
  refine ⟨by omega,⟨fun z => bit (suffixXor (fstB z)) 0,fun z _ => ?_⟩,?_⟩
  · simp [view]
  intro u v w hu hv
  rw [List.length_eq_zero_iff.mp hu,List.length_eq_zero_iff.mp (show v.length = 0 by omega)]
  refine ⟨unary (2*0+1+(2*m+1+0)) ++ [false] ++ unary 0 ++ [false] ++
    unary m ++ [false],w,fun x hx => ?_⟩
  simp [view,codeAt,joinB,hx,List.append_assoc]; congr 1; omega

end OWF.DecisionGame
