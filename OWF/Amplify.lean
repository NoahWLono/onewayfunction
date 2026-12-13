import OWF.WAttack
import OWF.WHard
import OWF.WSliceCount
import OWF.WUnion
import OWF.Universal
import OWF.Tag

namespace OWF.Amp

private theorem lift_avoid (bad : Bits → Bool) (m w n D : Nat)
    (hlo : m^(w+2) ≤ n)
    (he : 2 * m^D * ((words m).filter (fun x => !(bad x))).length^(m^(w+1)) <
      (2^m)^(m^(w+1))) :
    2*m^D * ((words n).filter (avoids bad m (m^(w+1)))).length < 2^n := by
  have ht : m*m^(w+1) ≤ n := by rwa [Nat.mul_comm, ← Nat.pow_succ]
  let b := n - m*m^(w+1)
  have hn : n = m*m^(w+1)+b := (Nat.add_sub_of_le ht).symm
  rw [hn, avoid_count, Nat.pow_add 2 (m*m^(w+1)) b, Nat.pow_mul 2 m (m^(w+1)), ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right he (Nat.pow_pos (by decide))

/-- Verifying every candidate allows a reduction to reuse its tape across
    positions and lengths. Independence between fresh tapes is used in the separate
    repetition argument for locating a set of hard inputs. -/
theorem amplify {f : Bits → Bits} {w : Nat} (hp : Poly f) (hf : Weak f w) :
    OneWay (batch f w) := by
  refine ⟨poly_batch hp w, ?_⟩
  intro A ha k d
  let D := (2*(w+2))*d
  let J := 1+D+(w+1)
  obtain ⟨B,hB,l,hinv⟩ := attack hp w ha k
  obtain ⟨N,hN⟩ := hard_set hp hf hB l J
  obtain ⟨M,hM⟩ := avoid_decay w D
  let K := max 2 (max N M)
  refine ⟨K^(w+2),fun n hn => ?_⟩
  obtain ⟨m,hm,hlo,hhi⟩ := cover w K n hn
  unfold K at hm
  obtain ⟨bad,hmass,hrare⟩ := hN m (by omega)
  have havo := lift_avoid bad m w n D hlo (hM m (by omega) _ _ (Nat.pow_pos (by decide)) hmass)
  have hd : n^d ≤ m^D := by
    unfold D
    rw [Nat.pow_mul, Nat.pow_mul]
    apply Nat.pow_le_pow_left
    apply Nat.le_trans (Nat.le_of_lt hhi)
    apply Nat.pow_le_pow_left
    rw [Nat.pow_two]
    have := Nat.mul_le_mul_left m (show 2 ≤ m by omega)
    omega
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hd)
  apply random_union bad (batch f w) A m (m^(w+1)) n k (m^D) havo
  intro i hi
  obtain ⟨hcoins,hu⟩ := hinv m n hlo hhi
  have hroom := block_room hlo hi
  let b := n - (m*i+m)
  let c := coins l m - (m*i + b + coins k n)
  have he : n = m*i+m+b := (Nat.add_sub_of_le hroom).symm
  have hc : coins l m = m*i + b + coins k n + c := by unfold c; omega
  have hscale : 2*m^D*m^(w+1) ≤ m^J := by
    unfold J
    rw [Nat.pow_add m (1+D) (w+1), Nat.pow_add m 1 D, Nat.pow_one]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 2 ≤ m by omega))
  apply Nat.le_trans (Nat.mul_le_mul_right _ hscale)
  apply rare_slice f (batch f w) A B k l n m i b c (m^J) bad he hc hrare
  intro x u v r s hx hu' hv hr _
  exact hu i hi x u v r s hx hu' hv hr

/-- The open question can be stated as a constant average failure lower
    bound for one fixed map. -/
def HalfHard (g : Bits → Bits) : Prop :=
  ∀ A : Attack, Poly A → ∀ k : Nat, ∃ N, ∀ n : Nat, N ≤ n →
    2 * successes g A k n ≤ trials k n

theorem secure_half {g : Bits → Bits} (hs : Secure g) : HalfHard g := by
  intro A ha k
  obtain ⟨N,hN⟩ := hs A ha k 1
  refine ⟨max 2 N,fun n hn => ?_⟩
  have hh := hN n (by omega)
  rw [Nat.pow_one] at hh
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_of_lt hh)

theorem half_weak {g : Bits → Bits} (h : HalfHard g) : Weak g 1 := by
  intro A ha k
  obtain ⟨N,hN⟩ := h A ha k
  refine ⟨max 2 N,fun n hn => ?_⟩
  have := hN n (by omega)
  have := failure_sum g A k n
  rw [Nat.pow_one]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 2 ≤ n by omega))
  omega

theorem weak_iff : (∃ f, Poly f ∧ ∃ w, Weak f w) ↔ ExistsOWF := by
  constructor
  · rintro ⟨f,hp,w,hw⟩
    exact ⟨batch f w,amplify hp hw⟩
  · rintro ⟨f,hp,hs⟩
    exact ⟨f,hp,1,half_weak (secure_half hs)⟩

theorem universal_half_iff : HalfHard Univ.universal ↔ ExistsOWF := by
  constructor
  · exact fun h => weak_iff.mp ⟨_,Univ.universal_poly,1,half_weak h⟩
  · exact fun h => secure_half (Univ.security_iff.mpr h)

theorem any_iff_half : ExistsAnyOWF ↔ HalfHard Univ.universal :=
  existsAnyOWF_iff.trans universal_half_iff.symm

end OWF.Amp
