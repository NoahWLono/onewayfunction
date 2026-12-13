import OWF.KeyIndex
import OWF.KeyPacking

namespace OWF.Keys

private abbrev Arg := (Bits × Bits × Bits) × Bits

private def trial (i : Nat) (B : KeyAttack) (l : Nat) : Univ.Trial := fun p =>
  let m := p.1.1.length
  let n := p.2.length
  let r := (p.1.2.2.drop (n-m)).take (coins l n)
  (B (key i m,p.2,p.1.2.1,r)).take m

private theorem poly_trial (i : Nat) {B : KeyAttack} (hb : Poly B) (l : Nat) :
    Poly (trial i B l) := by
  have hm : Poly (fun p : Arg => p.1.1) := Poly.fst.comp Poly.fst
  have hn : Poly (fun p : Arg => p.2) := Poly.snd
  have hd := Poly.drop.comp (Poly.pair ((UPoly.len hn).sub (UPoly.len hm))
    (Poly.snd.comp (Poly.snd.comp Poly.fst)))
  have hr := Poly.take.comp (Poly.pair ((Univ.poly_coins l).comp hn) hd)
  simp only [unary_length] at hr
  exact Poly.take.comp (hm.pair (hb.comp (((poly_key i).comp hm).pair
    (hn.pair ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair hr)))))

/-- All the attacker sees in a key is the index of one public program
    and a length. The key schedule below is fixed before the attack. -/
def HardSchedule (i p : Nat) : Prop :=
  ∀ B : KeyAttack, Poly B → ∀ l : Nat, ∃ M, ∀ m n : Nat,
    M ≤ m → (m+2)^p ≤ n → n ≤ (m+3)^p →
    2 * successes (row family (key i m)) (applyKey B (key i m)) l n ≤ trials l n

theorem long_schedule {f : Bits → Bits} (hf : OneWay f) (d : Nat) :
    ∃ i p : Nat, 1 ≤ p ∧ d ≤ p ∧ HardSchedule i p := by
  obtain ⟨i,t,hprog⟩ := VM.eval_complete (VM.compile hf.1)
  let p := t+d+1
  refine ⟨i,p,by omega,by omega,fun B hb l => ?_⟩
  have hlim : UPoly (fun x : Bits => (x.length+3)^p) :=
    ((UPoly.len Poly.ident).add (UPoly.const 3)).pow p
  obtain ⟨A,ha,hsearch⟩ := Univ.search (M := fun m => (m+3)^p) hf.1 (poly_trial i hb l) hlim
  obtain ⟨k,hk⟩ := Univ.tape_room (2*p) l
  obtain ⟨M,hM⟩ := Amp.secure_half hf.2 A ha k
  refine ⟨M,fun m n hm hlo hhi => ?_⟩
  have hlen : m ≤ n := Nat.le_trans (by omega) (Nat.le_trans (Nat.le_pow (by omega)) hlo)
  have htape := hk m n (by
    rw [Nat.pow_mul]
    exact Nat.le_trans hhi (Nat.pow_le_pow_left (by
      rw [Nat.pow_two]
      have := Nat.mul_le_mul_left (m+2) (show 2 ≤ m+2 by omega)
      omega) _))
  have hrow (x : Bits) (hx : x.length = n) : row family (key i m) x = f (x.take m) := by
    rw [family_key i m n x hx hlen]
    apply hprog
    rw [List.length_take,hx,Nat.min_eq_left hlen]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hlo
  let a := key i m
  let d := coins k m - (n-m + coins l n)
  have hs : successes (row family a) (applyKey B a) l n * trials k m ≤
      successes f A k m * trials l n := by
    apply slice_transfer_scaled f _ _ _ _ _ _ _ 0 (n-m) d (by omega) (by unfold d; omega)
    intro x u v r s hx hu hv hr _ hw
    obtain rfl := List.length_eq_zero_iff.mp hu
    rw [List.nil_append, hrow (x++v) (by simp only [List.length_append]; omega),← hx,
      List.take_left] at hw
    rw [List.nil_append]
    have hwin := of_decide_eq_true hw
    let z := B (a,unary n,f x,r)
    have hz : z.length = n ∧ row family a z = f x := hwin
    have he : trial i B l ((unary m,f x,v ++ r ++ s),unary n) = z.take m := by
      simp only [trial,unary_length,← hv,List.append_assoc,List.drop_left,← hr,List.take_left]
      rfl
    apply hsearch m n (f x) _ hhi
    · rw [he,List.length_take,hz.1,Nat.min_eq_left hlen]
    · rw [he,← hrow _ hz.1]
      exact hz.2
  have hpos : 0 < trials k m := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [Nat.mul_assoc, Nat.mul_comm (trials l n)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hs)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (hM m hm)

theorem schedule_of_oneWay {f : Bits → Bits} (hf : OneWay f) :
    ∃ i p : Nat, 1 ≤ p ∧ HardSchedule i p := by
  obtain ⟨i,p,hp,_,hs⟩ := long_schedule hf 0
  exact ⟨i,p,hp,hs⟩

end OWF.Keys
