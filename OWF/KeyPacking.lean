import OWF.KeyAttack
import OWF.KeyCount
import OWF.Asymptotic

namespace OWF.Keys

private theorem room (c : Nat) :
    ∃ M, ∀ m n : Nat, M ≤ m → m^2 ≤ n → ∀ a : Bits, 2^a.length ≤ m^c →
      m + (2*a.length + 1) ≤ n := by
  obtain ⟨N,hN⟩ := exp_dominates_mul 1 c
  refine ⟨max 4 N,fun m n hm hn a ha => ?_⟩
  have hv := hN m (by omega)
  rw [Nat.one_mul] at hv
  have hl : a.length < m := Nat.lt_of_not_ge (fun he =>
    Nat.not_le.mpr hv (Nat.le_trans (Nat.pow_le_pow_right (by omega) he) ha))
  rw [Nat.pow_two] at hn
  have := Nat.mul_le_mul_left m (show 4 ≤ m by omega)
  omega

private theorem scale {m n c w : Nat} {a : Bits} (hm : 2 ≤ m)
    (hn : m^2 ≤ n) (ha : 2^a.length ≤ m^c) :
    m^w * 2^(2*a.length+1) ≤ n^(w+2*c+1) := by
  apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.le_trans (Nat.le_pow (by decide)) hn) _)
  rw [Nat.pow_succ m (w+2*c), Nat.pow_add m w, Nat.pow_succ 2, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul _ hm
  rw [Nat.mul_comm 2, Nat.pow_mul, Nat.mul_comm 2 c, Nat.pow_mul]
  exact Nat.pow_le_pow_left ha _

private theorem transfer {s t u v a b c : Nat} (hu : 0 < u)
    (h : s*v ≤ b*t*u) (hs : u ≤ a*s) (hb : a*b ≤ c) : v ≤ c*t := by
  apply Nat.le_of_mul_le_mul_right _ hu
  calc
    v*u = u*v := Nat.mul_comm _ _
    _ ≤ a*s*v := Nat.mul_le_mul_right _ hs
    _ = a*(s*v) := Nat.mul_assoc _ _ _
    _ ≤ a*(b*t*u) := Nat.mul_le_mul_left _ h
    _ = a*b*t*u := by simp only [Nat.mul_assoc]
    _ ≤ c*t*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)

/-- The key may depend on the attack, tape exponent and length. We do
    not need a procedure choosing the key. The public map samples it. -/
theorem weak_packed {F : Bits × Bits → Bits} {c w : Nat}
    (hp : Poly F) (hh : HardKeys F c w) : Amp.Weak (packed F) (w+2*c+1) := by
  intro A ha k
  obtain ⟨B,hB,l,hr⟩ := reduce hp ha k
  obtain ⟨M,hM⟩ := hh B hB l
  obtain ⟨K,hK⟩ := room c
  let j := max 2 (max M K)
  refine ⟨j^2,fun n hn => ?_⟩
  obtain ⟨m,hm,hlo,hhi⟩ := Amp.cover 0 j n hn
  unfold j at hm
  obtain ⟨a,hlen,hbad⟩ := hM m (by omega)
  obtain ⟨htape,h⟩ := hr m n hlo hhi
  have hfail := failure_bound F A B k l n m a (hK m n (by omega) hlo a hlen)
    htape (h a)
  exact transfer (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    hfail hbad (scale (by omega) hlo hlen)

theorem hard_keys_iff :
    (∃ F : Bits × Bits → Bits, Poly F ∧ ∃ c w, HardKeys F c w) ↔ ExistsOWF := by
  rw [← Amp.weak_iff]
  constructor
  · rintro ⟨F,hp,c,w,hh⟩
    exact ⟨packed F,poly_packed hp,_,weak_packed hp hh⟩
  · rintro ⟨f,hp,w,hh⟩
    refine ⟨fun p => f p.2,hp.comp Poly.snd,0,w,fun B hB l => ?_⟩
    have hb : Poly (applyKey B []) := hB.comp ((Poly.const []).pair Poly.ident)
    obtain ⟨N,hN⟩ := hh _ hb l
    exact ⟨N,fun m hm => ⟨[],by simp,hN m hm⟩⟩

end OWF.Keys
