import OWF.ILTrial
import OWF.ILCollision
import OWF.ILSweep
import OWF.ILProgram
import OWF.ILRecovery
import OWF.ILGlobal
import OWF.ILParams
import OWF.ILMetric

namespace OWF.IL

private theorem padded {b L p q : Nat} {A : Bits → Bits} {P : Bits → Bool}
    (hl : b ≤ L) (ha : p * hits b A P ≤ q * 2^b) :
    p * hits L (fun r => A (r.take b)) P ≤ q * 2^L := by
  have he : hits L (fun r => A (r.take b)) P = 2^(L-b) * hits b A P := by
    have h := W_prefix b (L-b) (fun r => if P (A r) then 1 else 0)
    rw [Nat.add_sub_of_le hl] at h
    simp only [W,sum_map_indicator] at h
    exact h
  have ht : 2^L = 2^(L-b) * 2^b := by rw [← Nat.pow_add,Nat.sub_add_cancel hl]
  rw [he,ht,Nat.mul_left_comm,Nat.mul_left_comm q]
  exact Nat.mul_le_mul_left _ ha

/-- At the first useful length, the experiment has both a high enough
    acceptance rate and small bias. A successful proposal at any larger
    length is also accurate, regardless of the acceptance rate there. -/
private theorem fiber_bound {f : Bits → Bits} {B : Recover} (hs : Sound f B)
    (l n D t : Nat) (hn : 0 < n) (hD : 4 ≤ D) (hsmall : D ≤ 2^n)
    (decay : ∀ z b : Nat, z ≤ 2^b → 2^b ≤ 4*D*z → D * (2^b - z)^t ≤ (2^b)^t)
    (y : Bits) (P : Bits → Bool) (hpos : 0 < (fiber f n y).length)
    (he : ∀ j, j < 2*n+1 → D * total (fiber f n y) (error f B l n j) ≤
      (fiber f n y).length * mass l n) :
    (D-2)*(fiber f n y).length *
      hits (width l n*t*(2*n+1)) (fun r => sweep (width l n) t (single B n y) r (2*n+1)) P ≤
      (D * count (fiber f n y) P + (fiber f n y).length) * 2^(width l n*t*(2*n+1)) := by
  have hsize : (fiber f n y).length ≤ 2^n :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (words_length _))
  obtain ⟨j,hj,hl,hu⟩ := critical hpos hsize hD hsmall
  have hloss (k : Nat) (hk : j ≤ k) (hlt : k < 2*n+1) :=
    loss_bound hs l n k D (by omega) y
      (Nat.le_trans hl (Nat.pow_le_pow_right (by omega) hk)) (he k hlt)
  apply sweep_bound (Nat.lt_succ_of_le hj) hD hpos (List.length_filter_le _ _)
  · exact fun k hk hlt => trial_bias hs l n k D hn y P (by omega) (hloss k hk hlt)
  · apply decay
    · exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (words_length _))
    · exact trial_rate l n j D hn y hj hD hu (hloss j (Nat.le_refl _) (by omega))

private theorem normalize {D T a u v w : Nat} (_hD : 4 ≤ D) (hv : v ≤ u)
    (hpos : 0 < u*w) (ht : 4*T < D-2)
    (h : (D-2)*a ≤ (D*v + 2*u)*w) :
    T*a < T*(v*w) + w*u := by
  have hi : (D-2)*a ≤ (D-2)*(v*w) + 4*(u*w) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc 2] at h
    rw [Nat.sub_mul D 2 (v*w)]
    have := Nat.mul_le_mul_right w hv
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := D-2)
  rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm (D-2) T]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left T hi)
  rw [Nat.mul_add, ← Nat.mul_assoc T 4, Nat.mul_comm T 4, Nat.mul_comm w u]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ht hpos) _

/-- A single sampler, fixed before the band starts are chosen, matches all
    events of the joint distribution of the image and an original input. -/
theorem sampling_bands {f : Bits → Bits} (hf : Poly f) (h : ¬ExistsOWF)
    (d q : Nat) (hq : 1 ≤ q) :
    ∃ A : Attack, Poly A ∧ ∃ k : Nat, ∀ M : Nat, ∃ m : Nat, M ≤ m ∧
      ∀ n : Nat, m ≤ n → n ≤ m^q → Close f A k n d := by
  obtain ⟨e,w,K,hK⟩ := params d
  obtain ⟨B,hb,hc,hs,l,hL⟩ := recovery_bands hf h w q hq
  obtain ⟨A,ha,k,hA⟩ := sampler hb hc l e
  refine ⟨A,ha,k,fun M => ?_⟩
  obtain ⟨m,hm,he⟩ := hL (max 1 (max M K))
  refine ⟨m,by omega,fun n hmn htop P => ?_⟩
  let D := n^(d+2)
  obtain ⟨hD,hsmall,ht,hw,decay⟩ := hK n (by omega)
  have hr : 0 < mass l n := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hv : real f n P ≤ 2^n := by
    rw [real,W,sum_map_indicator]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (words_length _))
  apply normalize hD hv (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) ht
  have herr (j : Nat) (hj : j < 2*n+1) :
      D^3 * (2*n+1) * W n (error f B l n j) ≤ 2^n * mass l n :=
    Nat.le_trans (Nat.mul_le_mul_right _ hw) (he n hmn htop j (by omega))
  apply global_bound (A := A) (P := P) hD hr herr
  intro y
  dsimp only
  intro hpos hg
  simp only [(hA n).2]
  exact padded (hA n).1 (fiber_bound hs l n D ((n+2)^e) (by omega)
    hD hsmall decay y (P y) hpos hg)

/-- Distributional one-way functions are equivalent to ordinary ones. -/
theorem far_iff :
    (∃ f : Bits → Bits, Poly f ∧ ∃ d, Far f d) ↔ ExistsOWF := by
  constructor
  · rintro ⟨f,hf,d,hd⟩
    apply Classical.byContradiction
    intro h
    obtain ⟨A,ha,k,hk⟩ := sampling_bands hf h d 1 (by decide)
    obtain ⟨N,hN⟩ := hd A ha k
    obtain ⟨m,hm,hc⟩ := hk N
    exact hN m hm (hc m (Nat.le_refl _) (by simp))
  · rintro ⟨f,hf,hs⟩
    exact ⟨f,hf,1,secure_far hs⟩

end OWF.IL
