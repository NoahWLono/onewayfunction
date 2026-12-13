import OWF.Universal
import OWF.ULocalReads
import OWF.ULocalCount
import OWF.Threshold

namespace OWF.Univ

/-- On a fixed slice, the universal output is an affine embedding
    (fixed prefix and suffix) of exactly the target difference string. -/
theorem embeds_diff {i m n : Nat} (hi : i < n) (hm : m < n)
    (he : ∀ x : Bits, x.length = m → VM.eval (unary n,unary i,x) = diff x)
    (u v : Bits) (hu : u.length = offset i m) (hn : u.length + m + v.length = n) :
    ∃ a b : Bits, ∀ x : Bits, x.length = m →
      universal (u ++ x ++ v) = a ++ diff x ++ b := by
  let z := u ++ unary m ++ v
  have hl : z.length = n := by simp [z]; omega
  obtain ⟨a,b,hab⟩ := replace_affine VM.eval i m z (by omega) (by omega) m
  refine ⟨a,b,fun x hx => ?_⟩
  rw [← hab (diff x) (by simp [hx])]
  symm
  apply replace_eq (x := u ++ x ++ v)
  · simp [z,hx]
  · have h : (u ++ x ++ v).length = n := by simp [hx]; omega
    rw [h, slice_middle hu hx, he _ hx]
  · intro j l _ _ hne
    exact slice_other hu (unary_length _) hx hne

/-- A correct preimage must recover the original string on this slice. -/
theorem extract_diff {i m n : Nat} (hi : i < n) (hm : m < n)
    (he : ∀ x : Bits, x.length = m → VM.eval (unary n,unary i,x) = diff x)
    (u x v z : Bits) (hu : u.length = offset i m) (hx : x.length = m)
    (hn : u.length + m + v.length = n) (hz : z.length = n)
    (hs : universal z = universal (u ++ x ++ v)) : slice i m z = x := by
  have hlen : (u ++ x ++ v).length = n := by simp [hx]; omega
  have hl : (slice i m z).length = m := by
    simp only [slice,List.length_take,List.length_drop]
    omega
  have ho := product_eq (E := VM.eval) (x := z) (z := u ++ x ++ v) (i := i) (j := m)
    (hz.trans hlen.symm) hs (by omega) (by omega)
  rw [hz,hlen,slice_middle hu hx, he _ hl, he x hx] at ho
  exact diff_inj ho

theorem local_bound {i m n : Nat} (hi : i < n) (hm : m < n)
    (he : ∀ x : Bits, x.length = m → VM.eval (unary n,unary i,x) = diff x)
    (hroom : offset i m + m ≤ n)
    {A : Attack} {k q : Nat} (ha : Local.LocalAt A k n q) :
    2 ^ Local.blocks m q * successes universal A k n ≤ trials k n := by
  apply localized_count universal A m (offset i m) (n - (offset i m + m)) n q k (by omega)
  intro u v r hu hv hr
  have hn : u.length + m + v.length = n := by omega
  obtain ⟨a,b,h⟩ := embeds_diff hi hm he u v hu hn
  let g := fun y => slice i m (A (unary n,a ++ padded y m ++ b,r))
  have hg : ∀ j, Reads q (fun y => bit (g y) j) :=
    reads_embedded (A := fun y => A (unary n,y,r)) (ha r hr) a b i m
  apply Nat.le_trans _ (Local.upper hg m)
  apply Nat.mul_le_mul_left
  apply nodup_length_le_of_subset ((words_nodup m).sublist List.filter_sublist)
  intro x hx
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  have hlen := mem_words.mp hx
  obtain ⟨hz,hs⟩ := of_decide_eq_true hw
  have heq := extract_diff hi hm he u x v _ hu hlen hn hz hs
  rw [h x hlen] at heq
  exact List.mem_filter.mpr ⟨hx,decide_eq_true (by
    unfold g
    rw [padded_eq (show (diff x).length = m by simpa)]
    exact heq)⟩

private theorem exp_beats {m q d C : Nat}
    (hc : ∀ b, C ≤ b → (2 * 9 ^ d) * b ^ (2*d) < 2 ^ b)
    (hm : 9*C^2 < m) (hq : q*q ≤ m) : m^d < 2 ^ Local.blocks m q := by
  have hb := Local.root_to_blocks m q hq
  have ht : C ≤ Local.blocks m q + 1 := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_left (Nat.le_of_lt h) 2
    omega
  have he := hc _ ht
  rw [Nat.pow_mul, Nat.mul_assoc, ← Nat.mul_pow, Nat.pow_succ 2, Nat.mul_comm _ 2] at he
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hb d) (Nat.lt_of_mul_lt_mul_left he)

/-- One fixed positive inverse-power locality regime works against arbitrary
adaptive trees per answer bit, uniformly over all attackers at each length. -/
theorem universal_local :
    ∃ p : Nat, 1 ≤ p ∧ ∀ d : Nat, ∃ N, ∀ n : Nat, N ≤ n →
      ∀ (A : Attack) (k q : Nat), q^p ≤ n → Local.LocalAt A k n q →
      n^d * successes universal A k n < trials k n := by
  obtain ⟨i,t,he⟩ := VM.eval_complete (VM.compile poly_diff)
  obtain ⟨M,hM⟩ := offset_bound i
  let e := t+8
  have ep : 1 ≤ e := by unfold e; omega
  refine ⟨2*(2*e), by omega, fun d => ?_⟩
  let D := 2*e*d
  obtain ⟨C,hC⟩ := exp_dominates_mul (2*9^D) (2*D)
  let j := 3+i+M+9*C^2
  refine ⟨(j+2)^e, fun n hn A k q hq ha => ?_⟩
  obtain ⟨m,hm,lo,up⟩ := cover e j n ep hn
  unfold j at hm
  have large : m+2 ≤ n := by
    have := Nat.pow_le_pow_right (by omega : 0 < m+2) ep
    rw [Nat.pow_one] at this
    omega
  have high : n < m^(2*e) := by
    rw [Nat.pow_mul]
    apply Nat.lt_of_lt_of_le up
    apply Nat.pow_le_pow_left
    rw [Nat.pow_two]
    have := Nat.mul_le_mul_left m (show 2 ≤ m by omega)
    omega
  have hsmall : q*q ≤ m := by
    rw [Nat.pow_mul, Nat.pow_two] at hq
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_left (Nat.le_of_lt h) (2*e)
    omega
  have hexp := exp_beats hC (by omega : 9*C^2 < m) hsmall
  unfold D at hexp
  rw [Nat.pow_mul m (2*e)] at hexp
  have hlt := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_lt high) d) hexp
  have room := Nat.le_trans (hM m (by omega))
    (Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < m+2) (by unfold e; omega : 8 ≤ e)) lo)
  have fits (x : Bits) (hx : x.length = m) : VM.eval (unary n,unary i,x) = diff x :=
    he x n (by rw [hx]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega)
      (by unfold e; omega : t ≤ e)) lo)
  have bound := local_bound (by omega : i < n) (by omega : m < n) fits room ha
  by_cases hz : successes universal A k n = 0
  · rw [hz, Nat.mul_zero]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hz)) bound

end OWF.Univ
