import OWF.Scalar

/-! Common intervals of inversion for finite families.
An attack that inverts the universal candidate at a single length can be
transferred to each member at every length in a polynomial band.
The same reductions handle infinitely many such bands. -/

namespace OWF.Univ

/-- The exponent in the upper limit can be arbitrarily large and fixed.
The lower limit does not depend on the chosen upper exponent. -/
theorem reduce_wide {f : Bits → Bits} (hf : Poly f) (A : Attack) (ha : Poly A) (k : Nat) :
    ∃ p : Nat, ∀ e : Nat, p ≤ e → ∃ B : Attack, Poly B ∧ ∃ l M : Nat,
      ∀ m n : Nat, M ≤ m → (m+2)^p ≤ n → n ≤ (m+3)^e →
        successes universal A k n * trials l m ≤ successes f B l m * trials k n := by
  obtain ⟨row,t,he⟩ := VM.eval_complete (VM.compile hf)
  obtain ⟨M,hM⟩ := offset_bound row
  let p := t+8
  refine ⟨p,fun e _ => ?_⟩
  have ht : UPoly (fun x : Bits => (x.length+3)^e) :=
    ((UPoly.len Poly.ident).add (UPoly.const 3)).pow e
  obtain ⟨B,hB,hsearch⟩ := search (M := fun m => (m+3)^e) hf (poly_attempt ha k row) ht
  obtain ⟨l,hl⟩ := tape_room (2*e) k
  refine ⟨B,hB,l,max row M,fun m n hm hn hmax => ?_⟩
  have room := Nat.le_trans (hM m (by omega))
    (Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < m+2) (by unfold p; omega : 8 ≤ p)) hn)
  have hlarge : m+2 ≤ n := by
    have := Nat.pow_le_pow_right (by omega : 0 < m+2) (by unfold p; omega : 1 ≤ p)
    rw [Nat.pow_one] at this
    exact Nat.le_trans this hn
  have htape := hl m n (by
    rw [Nat.pow_mul]
    apply Nat.le_trans hmax
    apply Nat.pow_le_pow_left
    rw [Nat.pow_two, Nat.mul_succ, Nat.succ_mul]; omega)
  let a := offset row m
  let b := n - (a + m)
  let c := coins l m - (a+b+coins k n)
  have hbox : a + m + b = n := Nat.add_sub_of_le room
  apply slice_transfer_scaled f universal A B k l n m a b c hbox.symm (by unfold c; omega)
  intro x u v r s hx hu hv hr _ hw
  have fits (z : Bits) (hz : z.length = m) : VM.eval (unary n,unary row,z) = f z :=
    he z n (by rw [hz]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega)
      (by unfold p; omega : t ≤ p)) hn)
  have hgood := trial_correct f A k row m n (by omega) (by omega) fits
    x u v r s hx hu hv hr room hw
  exact hsearch m n (f x) _ hmax hgood.1 hgood.2

/-- Select a common lower exponent for the finite family before selecting
the upper exponent. Each inversion algorithm can depend on the entire family. -/
private theorem many_wide (fs : List (Bits → Bits)) (hfs : ∀ f ∈ fs, Poly f)
    (A : Attack) (ha : Poly A) (k : Nat) :
    ∃ p : Nat, 1 ≤ p ∧ ∀ e : Nat, p ≤ e →
      ∃ (M : Nat) (B : (Bits → Bits) → Attack) (l : (Bits → Bits) → Nat),
      (∀ f ∈ fs, Poly (B f)) ∧ ∀ m n : Nat, M ≤ m → (m+2)^p ≤ n → n ≤ (m+3)^e →
      ∀ f ∈ fs,
        successes universal A k n * trials (l f) m ≤ successes f (B f) (l f) m * trials k n := by
  classical
  induction fs with
  | nil => exact ⟨1, Nat.le_refl _, fun _ _ =>
      ⟨0, fun _ => A, fun _ => k, fun _ h => by contradiction,
        fun _ _ _ _ _ _ h => by contradiction⟩⟩
  | cons f fs ih =>
    obtain ⟨p,hred⟩ := reduce_wide (hfs f (by simp)) A ha k
    obtain ⟨r,hr,hmore⟩ := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    refine ⟨max p r,by omega,fun e he => ?_⟩
    obtain ⟨C,hC,s,K,hs⟩ := hred e (by omega)
    obtain ⟨N,B,l,hB,hl⟩ := hmore e (by omega)
    refine ⟨max K N,fun g => if g = f then C else B g,fun g => if g = f then s else l g,
      fun g hg => ?_,fun m n hm hlo hhi g hg => ?_⟩
    · by_cases h : g = f
      · simpa only [h, if_true] using hC
      · simpa only [h, if_false] using hB g ((List.mem_cons.mp hg).resolve_left h)
    · by_cases h : g = f
      · simpa only [h, if_true] using hs m n (by omega)
          (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)) hlo) hhi
      · simpa only [h, if_false] using hl m n (by omega)
          (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)) hlo) hhi
          g ((List.mem_cons.mp hg).resolve_left h)

/-- Compare the denominators by cross multiplication, including strict error. -/
private theorem small_error {S T X Y a b : Nat} (hY : 0 < Y)
    (htransfer : S * Y ≤ X * T) (hle : a ≤ b)
    (hsmall : b * (T - S) < T) : a * (Y - X) < Y := by
  have hsub : (Y - X) * T ≤ (T - S) * Y := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm Y T]
    exact Nat.sub_le_sub_left htransfer _
  apply Nat.lt_of_mul_lt_mul_right (a := T)
  rw [Nat.mul_assoc, Nat.mul_comm Y T]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul hle hsub)
  rw [← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hsmall hY

/-- No weakly hard universal candidate means one fixed attack has arbitrarily
small inverse-polynomial error at unboundedly many lengths. Its code and
tape exponent can depend on the requested degree. -/
theorem near_perfect (h : ¬ExistsOWF) (d : Nat) :
    ∃ A : Attack, Poly A ∧ ∃ k : Nat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
      n^d * (trials k n - successes universal A k n) < trials k n := by
  have no : ¬Amp.Weak universal d :=
    fun hw => h (Amp.weak_iff.mp ⟨_,universal_poly,_,hw⟩)
  unfold Amp.Weak at no
  obtain ⟨A,hA⟩ := Classical.not_forall.mp no
  have hp : Poly A := Classical.byContradiction (fun h => hA (fun h' => False.elim (h h')))
  obtain ⟨k,hk⟩ := Classical.not_forall.mp (fun z => hA (fun _ => z))
  refine ⟨A,hp,k,fun N => ?_⟩
  obtain ⟨n,hn⟩ := Classical.not_forall.mp (fun z => hk ⟨N,z⟩)
  have hge : N ≤ n := by
    apply Nat.le_of_not_gt
    exact fun hl => hn (fun e => False.elim (Nat.not_le.mpr hl e))
  have hlt := Nat.lt_of_not_ge (fun e => hn (fun _ => e))
  have hsum := Amp.failure_sum universal A k n
  refine ⟨n,hge,?_⟩
  rw [← hsum, Nat.add_sub_cancel_right, hsum]
  exact hlt

private theorem band_left {m t q : Nat} (hm : 1 ≤ m) (ht : t ≤ m^q) :
    t+2 ≤ (m+2)^(q+1) := by
  have hpow := Nat.pow_le_pow_left (show m ≤ m+2 by omega) q
  have hpos : 1 ≤ (m+2)^q := Nat.pow_pos (by omega)
  have hi := Nat.mul_le_mul_left ((m+2)^q) (show 3 ≤ m+2 by omega)
  rw [Nat.pow_succ]
  omega

/-- Arbitrarily wide bands of simultaneous inversion with arbitrarily small
inverse-polynomial error. The algorithms are fixed before the starts of the
bands are quantified. They may depend on the finite family and on q and d. -/
def CommonBands : Prop :=
  ∀ q d : Nat, 1 ≤ q → 1 ≤ d →
    ∀ fs : List (Bits → Bits), (∀ f ∈ fs, Poly f) →
    ∃ (B : (Bits → Bits) → Attack) (l : (Bits → Bits) → Nat),
      (∀ f ∈ fs, Poly (B f)) ∧
      ∀ M : Nat, ∃ m : Nat, M ≤ m ∧
        ∀ t : Nat, m ≤ t → t ≤ m^q → ∀ f ∈ fs,
          t^d * (trials (l f) t - successes f (B f) (l f) t) < trials (l f) t

theorem common_bands (h : ¬ExistsOWF) : CommonBands := by
  intro q d _ _ fs hfs
  obtain ⟨A,hA,k,hk⟩ := near_perfect h d
  obtain ⟨p,hp,hw⟩ := many_wide fs hfs A hA k
  let e := (q+1)*p
  have he : p ≤ e := by unfold e; rw [Nat.succ_mul]; omega
  obtain ⟨K,B,l,hB,hl⟩ := hw e he
  refine ⟨B,l,hB,fun M => ?_⟩
  let J := max 1 (max K M)
  obtain ⟨n,hn,hsmall⟩ := hk ((J+2)^e)
  obtain ⟨m,hm,hlo,hhi⟩ := cover e J n (by omega) hn
  unfold J at hm
  refine ⟨m,by omega,fun t htm ht f hf => ?_⟩
  have left : (t+2)^p ≤ n := by
    unfold e at hlo
    rw [Nat.pow_mul] at hlo
    exact Nat.le_trans (Nat.pow_le_pow_left (band_left (by omega) ht) _) hlo
  have right : n ≤ (t+3)^e :=
    Nat.le_trans (Nat.le_of_lt hhi) (Nat.pow_le_pow_left (by omega) _)
  have htn : t ≤ n := by
    have := Nat.pow_le_pow_right (by omega : 0 < t+2) hp
    rw [Nat.pow_one] at this
    omega
  exact small_error
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (hl t n (by omega) left right f hf) (Nat.pow_le_pow_left htn d) hsmall

theorem common_bands_iff : CommonBands ↔ ¬ExistsOWF := by
  refine ⟨fun h h' => ?_,common_bands⟩
  obtain ⟨B,l,hB,hbands⟩ := h 1 1 (by decide) (by decide) [universal]
    (fun f hf => by simpa only [List.mem_singleton.mp hf] using universal_poly)
  obtain ⟨N,hN⟩ := Amp.universal_half_iff.mpr h' _ (hB universal (by simp)) (l universal)
  obtain ⟨m,hm,hgood⟩ := hbands (max 2 N)
  have hi := hgood m (Nat.le_refl _) (by simp) universal (by simp)
  rw [Nat.pow_one] at hi
  have hx := hN m (by omega)
  have hy := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 2 ≤ m by omega)) hi
  omega

/-- If the threshold does not diverge, then every fixed polynomial width
admits a bound that it fails to exceed throughout arbitrarily late intervals. -/
theorem low_bands (h : ¬ExistsOWF) (q : Nat) (hq : 1 ≤ q) :
    ∃ b : Nat, ∀ M : Nat, ∃ m : Nat, M ≤ m ∧
      ∀ t : Nat, m ≤ t → t ≤ m^q → threshold t ≤ b := by
  obtain ⟨B,l,hB,hbands⟩ := common_bands h q 1 hq (by decide) [universal]
    (fun f hf => by simpa only [List.mem_singleton.mp hf] using universal_poly)
  obtain ⟨c,hc,N,hN⟩ := dominates (hB universal (by simp)) (l universal)
  refine ⟨c,fun M => ?_⟩
  obtain ⟨m,hm,hgood⟩ := hbands (max (max 2 c) (max M N))
  refine ⟨m,by omega,fun t htm ht => Nat.le_of_not_gt (fun hhigh => ?_)⟩
  have hh := (threshold_gt (b := c) (by omega : c ≤ t)).mp hhigh c (Nat.le_refl _)
  have hx := half_transfer universal (B universal) (solver c) _ _ t hc
    (fun x r s h1 h2 _ => hN t (by omega) x r s h1 h2) hh
  have hi := hgood t htm ht universal (by simp)
  rw [Nat.pow_one] at hi
  have hy := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 2 ≤ t by omega)) hi
  omega

/-- It suffices to prove high values at just one length per interval,
for any one fixed polynomial width common to all thresholds. -/
theorem band_peaks_iff (q : Nat) (hq : 1 ≤ q) :
    (∀ b : Nat, ∃ M : Nat, ∀ m : Nat, M ≤ m →
      ∃ t : Nat, m ≤ t ∧ t ≤ m^q ∧ b < threshold t) ↔ ExistsOWF := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hno
    obtain ⟨b,hb⟩ := low_bands hno q hq
    obtain ⟨M,hM⟩ := h b
    obtain ⟨m,hm,hsmall⟩ := hb M
    obtain ⟨t,ht,ht',htall⟩ := hM m hm
    exact Nat.not_lt.mpr (hsmall t ht ht') htall
  · intro h b
    obtain ⟨M,hM⟩ := divergence_iff.mpr h b
    refine ⟨max M 1,fun m hm => ⟨m,Nat.le_refl _,?_,hM m (by omega)⟩⟩
    simpa using Nat.pow_le_pow_right (show 0 < m by omega) hq

end OWF.Univ
