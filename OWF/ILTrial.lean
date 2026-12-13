import OWF.ILHash

namespace OWF.IL

/-- Matrices and inverter tapes are common across all targets in this sum.
    The unused portion of the uniform target contributes the leading factor. -/
private def raw (B : Recover) (l n k : Nat) (y : Bits) (p : Bits → Bool) :=
  W (seedLen n) (fun h => W (tapeLen l n) (fun r =>
    hits k (fun u => call B n k y h u r) p))

private theorem wc (b : Nat) {F G : Bits → Nat}
    (he : ∀ r : Bits, r.length = b → F r = G r) : W b F = W b G :=
  Nat.le_antisymm (W_mono b (fun r hr => Nat.le_of_eq (he r hr)))
    (W_mono b (fun r hr => Nat.le_of_eq (he r hr).symm))

private theorem scale (b c : Nat) (F : Bits → Nat) :
    c * W b F = W b (fun r => c * F r) := by
  unfold W
  induction words b <;> simp [*,Nat.mul_add]

private theorem split_trial (B : Recover) (l n k : Nat) (hk : k ≤ 2*n)
    (y : Bits) (p : Bits → Bool) :
    hits (width l n) (single B n y k) p =
      2^(2*n-k) * raw B l n k y p := by
  have hit (b : Nat) (g : Bits → Bits) : hits b g p = W b (fun r => if p (g r) then 1 else 0) := by
    simp only [W,hits,count,sum_map_indicator]
  simp only [raw,hit]
  rw [width,Nat.add_assoc, W_split, scale]
  apply wc
  intro h hh
  have first (z : Bits) : (h++z).take (seedLen n) = h := by rw [← hh,List.take_left]
  have rest (z : Bits) : (h++z).drop (seedLen n) = z := by rw [← hh,List.drop_left]
  simp only [single,first,rest]
  rw [W_split,W_swap]
  rw [scale]
  apply wc
  intro r _
  have mid (u : Bits) (hu : u.length = 2*n) :
      (u++r).take k = u.take k ∧ (u++r).drop (2*n) = r :=
    ⟨List.take_append_of_le_length (by omega),by rw [← hu,List.drop_left]⟩
  apply Eq.trans (b := W (2*n) (fun u =>
    if p (call B n k y h (u.take k) r) then 1 else 0))
  · exact wc _ (fun u hu => by rw [(mid u hu).1,(mid u hu).2])
  have he := W_prefix k (2*n-k) (fun u => if p (call B n k y h u r) then 1 else 0)
  rw [Nat.add_sub_of_le hk] at he
  exact he

private theorem upper {f : Bits → Bits} {B : Recover} (hs : Sound f B)
    (n k : Nat) (y h r : Bits) (p : Bits → Bool) :
    hits k (fun u => call B n k y h u r) (positive p) ≤ count (fiber f n y) p := by
  unfold hits count
  conv => rhs; rw [← List.length_map (f := digest n k h)]
  apply nodup_length_le_of_subset ((words_nodup _).sublist List.filter_sublist)
  intro u hu
  have hw := (List.mem_filter.mp hu).2
  obtain ⟨hv,hp⟩ := Bool.and_eq_true _ _ |>.mp hw
  obtain ⟨hz,hy,he⟩ := hs n k y h u r hv
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_filter.mpr
    ⟨mem_words.mpr hz,decide_eq_true hy⟩,hp⟩,he⟩

private theorem lower {f : Bits → Bits} (B : Recover) (n k : Nat)
    (hn : 0 < n) (y h r : Bits) :
    (fiber f n y).length ≤ hits k (fun u => call B n k y h u r) valid +
      total (fiber f n y) (fun x =>
        if call B n k (f x) h (digest n k h x) r = x then 0 else 1) := by
  let g := fun x => call B n k (f x) h (digest n k h x) r
  let good := fun x => decide (g x = x)
  let xs := fiber f n y
  have partition (zs : List Bits) : zs.length = (zs.filter good).length +
      total zs (fun x => if g x = x then 0 else 1) := by
    induction zs with
    | nil => rfl
    | cons x z ih =>
      unfold total at *
      by_cases e : g x = x <;> simp [List.filter_cons,good,e] at * <;> omega
  change xs.length ≤ _
  rw [partition xs]
  apply Nat.add_le_add_right
  unfold hits count
  conv => rhs; rw [← List.length_map (f := fun u => call B n k y h u r)]
  have ok (x : Bits) (hx : x ∈ xs.filter good) :
      x.length = n ∧ call B n k y h (digest n k h x) r = x := by
    obtain ⟨hx,he⟩ := List.mem_filter.mp hx
    obtain ⟨hx,hy⟩ := List.mem_filter.mp hx
    refine ⟨mem_words.mp hx,?_⟩
    rw [← of_decide_eq_true hy]
    exact of_decide_eq_true he
  apply nodup_length_le_of_subset (((words_nodup _).sublist List.filter_sublist).sublist
    List.filter_sublist)
  intro x hx
  obtain ⟨hl,he⟩ := ok x hx
  refine List.mem_map.mpr ⟨digest n k h x,List.mem_filter.mpr
    ⟨mem_words.mpr (by simp [digest]),?_⟩,he⟩
  simp only [he,valid]
  cases x with
  | nil => simp at hl; omega
  | cons => rfl

private theorem sum_loss {f : Bits → Bits} (B : Recover) (l n k : Nat)
    (hn : 0 < n) (y : Bits) :
    (fiber f n y).length * mass l n ≤
      raw B l n k y valid + total (fiber f n y) (loss f B l n k) := by
  let z := fiber f n y
  let fail := fun (x h r : Bits) =>
    if call B n k (f x) h (digest n k h x) r = x then 0 else 1
  have he : total z (loss f B l n k) = W (seedLen n) (fun h =>
      W (tapeLen l n) (fun r => total z (fun x => fail x h r))) := by
    unfold total loss W
    rw [sum_map_comm]
    exact congrArg List.sum (List.map_congr_left (fun h _ =>
      sum_map_comm z (words (tapeLen l n)) (fun x r => fail x h r)))
  have hs : z.length * mass l n = W (seedLen n) (fun _ => W (tapeLen l n) (fun _ => z.length)) := by
    rw [W_const,W_const,mass,Nat.mul_comm,Nat.mul_assoc]
  rw [hs,he]
  simp only [raw,W,← sum_map_add]
  apply sum_map_mono
  intro h _
  apply sum_map_mono
  intro r _
  exact lower B n k hn y h r

private theorem sum_positive {f : Bits → Bits} {B : Recover} (hs : Sound f B)
    (l n k : Nat) (y : Bits) (p : Bits → Bool) :
    raw B l n k y (positive p) ≤ count (fiber f n y) p * mass l n := by
  have he (v : Nat) : v * mass l n =
      W (seedLen n) (fun _ => W (tapeLen l n) (fun _ => v)) := by
    rw [W_const,W_const,mass,Nat.mul_comm,Nat.mul_assoc]
  rw [he]
  exact W_mono _ (fun h _ => W_mono _ (fun r _ => upper hs n k y h r p))

private theorem valid_lower {D s M V E : Nat} (h1 : s*M ≤ V+E) (h2 : D*E ≤ 2*s*M) :
    (D-2)*s*M ≤ D*V := by
  have h := Nat.mul_le_mul_left D h1
  rw [Nat.mul_add,← Nat.mul_assoc] at h
  rw [Nat.sub_mul,Nat.sub_mul]
  omega

/-- Once the hash has enough bits to isolate a typical member of this
    fiber, no event can be overrepresented by more than the stated factor
    among accepted proposals. No lower bound on its probability is needed. -/
theorem trial_bias {f : Bits → Bits} {B : Recover} (hs : Sound f B)
    (l n k D : Nat) (hn : 0 < n) (y : Bits) (p : Bits → Bool)
    (hk : k ≤ 2*n) (hloss : D * total (fiber f n y) (loss f B l n k) ≤
      2 * (fiber f n y).length * mass l n) :
    (D-2)*(fiber f n y).length * hits (width l n) (single B n y k) (positive p) ≤
      D * count (fiber f n y) p * hits (width l n) (single B n y k) valid := by
  have h := valid_lower (sum_loss B l n k hn y) hloss
  rw [split_trial _ _ _ _ hk,split_trial _ _ _ _ hk,Nat.mul_left_comm,
    Nat.mul_left_comm (D*_)]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_left _ (sum_positive hs l n k y p))
  rw [Nat.mul_left_comm, Nat.mul_comm D, Nat.mul_assoc _ D]
  exact Nat.mul_le_mul_left _ h

/-- The first level in the accurate region still has enough valid random
    targets to be found within a polynomial number of attempts. -/
theorem trial_rate {f : Bits → Bits} {B : Recover}
    (l n k D : Nat) (hn : 0 < n) (y : Bits)
    (hk : k ≤ 2*n) (hD : 4 ≤ D) (hj : 2^k ≤ 2*D*(fiber f n y).length)
    (hloss : D * total (fiber f n y) (loss f B l n k) ≤
      2 * (fiber f n y).length * mass l n) :
    2^(width l n) ≤ 4*D*hits (width l n) (single B n y k) valid := by
  have h := valid_lower (sum_loss B l n k hn y) hloss
  have hh : (fiber f n y).length * mass l n ≤ 2 * raw B l n k y valid := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D by omega)
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm D 2,Nat.mul_assoc 2]
    apply Nat.le_trans _ (Nat.mul_le_mul_left 2 h)
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have he : 2^(width l n) = 2^(2*n-k) * (2^k * mass l n) := by
    simp only [mass,← Nat.pow_add]
    congr 1
    unfold width; omega
  rw [he,split_trial _ _ _ _ hk,Nat.mul_left_comm (4*_)]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_right _ hj)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hh)
  exact Nat.le_of_eq (by rw [show 4 = 2 * 2 by decide]; ac_rfl)

end OWF.IL
