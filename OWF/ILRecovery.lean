import OWF.ILHash
import OWF.KeyBands

/-! Joint recovery across levels of linear hashing. A keyed row uses the
first n input bits as x and the next 2 n² bits as a matrix. The remaining
padding is ignored. This allows the ordinary keyed inversion bound to
apply to all levels on one common set of lengths. -/

namespace OWF.IL

private theorem digest_poly {X : Type} [Represent X] {n k : X → Nat} {h x : X → Bits}
    (hn : UPoly n) (hk : UPoly k) (hh : Poly h) (hx : Poly x) :
    Poly (fun s => digest (n s) (k s) (h s) (x s)) := by
  have ht := Poly.take.comp (Poly.pair (hn.mul hk) hh)
  simpa only [unary_length,digest] using
    poly_hash.comp (Poly.pair hn (Poly.pair hk (ht.pair hx)))

private def augmented (f : Bits → Bits) (p : Bits × Bits) : Bits :=
  let n := Amp.base 1 p.2.length
  let k := Keys.index p.2.length p.1
  let x := p.2.take n
  let h := (p.2.drop n).take (seedLen n)
  joinB (f x) (joinB h (digest n k h x))

private theorem augmented_poly {f : Bits → Bits} (hf : Poly f) : Poly (augmented f) := by
  have hn : UPoly (fun p : Bits × Bits => Amp.base 1 p.2.length) :=
    (Amp.poly_base 1).comp Poly.snd
  have hk := Keys.poly_index.comp (Poly.snd.pair (Poly.fst (X := Bits) (Y := Bits)))
  have hx := Poly.take.comp (Poly.pair hn Poly.snd)
  have hs := hn.mul ((UPoly.const 2).mul hn)
  have hh := Poly.take.comp (Poly.pair hs (Poly.drop.comp (Poly.pair hn Poly.snd)))
  simp only [unary_length] at hx hh
  exact (hf.comp hx).joinB (hh.joinB (digest_poly hn hk hh hx))

private abbrev Input := Bits × Bits × Bits × Bits × Bits × Bits

private def proposal (A : Keys.KeyAttack) : Recover := fun p =>
  let n := p.1.length
  let k := p.2.1.length
  let y := p.2.2.1
  let h := p.2.2.2.1
  let u := p.2.2.2.2.1
  let r := p.2.2.2.2.2
  (A (codeAt k,unary (n^3),joinB y (joinB h u),r)).take n

private theorem proposal_poly {A : Keys.KeyAttack} (ha : Poly A) : Poly (proposal A) := by
  have hn : UPoly (fun p : Input => p.1.length^3) := (UPoly.len Poly.fst).pow 3
  have hk : Poly (fun p : Input => codeAt p.2.1.length) :=
    codeAt_poly.comp (Poly.fst.comp Poly.snd)
  have hy : Poly (fun p : Input => p.2.2.1) := Poly.fst.comp (Poly.snd.comp Poly.snd)
  have hq : Poly (fun p : Input => p.2.2.2) := Poly.snd.comp (Poly.snd.comp Poly.snd)
  have hh := Poly.fst.comp hq
  have hu := Poly.fst.comp (Poly.snd.comp hq)
  have hr := Poly.snd.comp (Poly.snd.comp hq)
  exact Poly.take.comp (Poly.fst.pair
    (ha.comp (hk.pair (Poly.pair hn ((hy.joinB (hh.joinB hu)).pair hr)))))

private def verified (f : Bits → Bits) (A : Keys.KeyAttack) : Recover := fun p =>
  let z := proposal A p
  if decide (z.length = p.1.length ∧ f z = p.2.2.1 ∧
      digest p.1.length p.2.1.length p.2.2.2.1 z = p.2.2.2.2.1)
  then z else []

private theorem verified_poly {f : Bits → Bits} (hf : Poly f) {A : Keys.KeyAttack}
    (ha : Poly A) : Poly (verified f A) := by
  have hz := proposal_poly ha
  have hn : UPoly (fun p : Input => p.1.length) := UPoly.len Poly.fst
  have hk : UPoly (fun p : Input => p.2.1.length) := UPoly.len (Poly.fst.comp Poly.snd)
  have hy : Poly (fun p : Input => p.2.2.1) := Poly.fst.comp (Poly.snd.comp Poly.snd)
  have hq : Poly (fun p : Input => p.2.2.2) := Poly.snd.comp (Poly.snd.comp Poly.snd)
  have hh := Poly.fst.comp hq
  have hu := Poly.fst.comp (Poly.snd.comp hq)
  have hl := (UPoly.len hz).eq hn
  have hi := Poly.eqB.comp ((hf.comp hz).pair hy)
  have hd := Poly.eqB.comp ((digest_poly hn hk hh hz).pair hu)
  unfold verified
  simpa only [Bool.decide_and] using Poly.branch (hl.conj (hi.conj hd)) hz (Poly.const [])

private theorem verified_length (f : Bits → Bits) (A : Keys.KeyAttack)
    (n k : Nat) (y h u r : Bits) : (call (verified f A) n k y h u r).length ≤ n := by
  simp only [call,verified,unary_length,decide_eq_true_eq]
  split
  · next h => exact Nat.le_of_eq h.1
  · exact Nat.zero_le _

private theorem verified_sound (f : Bits → Bits) (A : Keys.KeyAttack) : Sound f (verified f A) := by
  intro n k y h u r hv
  simp only [call,verified,unary_length,decide_eq_true_eq] at hv ⊢
  split
  · assumption
  · next hn => rw [if_neg hn] at hv; contradiction

private theorem row_value (f : Bits → Bits) (n k : Nat) (z : Bits) (hz : z.length = n^3)
    (hk : k ≤ n^3) :
    let x := z.take n
    let h := (z.drop n).take (seedLen n)
    Keys.row (augmented f) (codeAt k) z = joinB (f x) (joinB h (digest n k h x)) := by
  have he : Amp.base 1 (n^3) = n :=
    Amp.base_eq 1 n _ (Nat.le_refl _) (Nat.pow_lt_pow_left (by omega) (by decide))
  simp only [Keys.row,augmented,hz,he,Keys.index_code k _ hk]

private theorem join_injective {x y z w : Bits} (h : joinB x y = joinB z w) :
    x = z ∧ y = w :=
  ⟨by simpa using congrArg fstB h,by simpa using congrArg sndB h⟩

private theorem recovered {f : Bits → Bits} {A : Keys.KeyAttack} {n k : Nat}
    {x h p r : Bits} (hn : 0 < n) (hk : k ≤ n^3)
    (hx : x.length = n) (hh : h.length = seedLen n)
    (hlen : (x ++ (h ++ p)).length = n^3)
    (hw : wins (Keys.row (augmented f) (codeAt k)) (Keys.applyKey A (codeAt k)) (n^3) r
      (Keys.row (augmented f) (codeAt k) (x ++ (h ++ p))) = true) :
    valid (call (verified f A) n k (f x) h (digest n k h x) r) = true := by
  have hei : Keys.row (augmented f) (codeAt k) (x ++ (h ++ p)) =
      joinB (f x) (joinB h (digest n k h x)) := by
    have htake : (x ++ (h ++ p)).take n = x := by rw [← hx,List.take_left]
    have hdrop : (x ++ (h ++ p)).drop n = h ++ p := by rw [← hx,List.drop_left]
    have hhash : (h ++ p).take (seedLen n) = h := by rw [← hh,List.take_left]
    simpa only [htake,hdrop,hhash] using row_value f n k _ hlen hk
  rw [hei] at hw
  let z := A (codeAt k,unary (n^3),joinB (f x) (joinB h (digest n k h x)),r)
  have hw' : z.length = n^3 ∧ Keys.row (augmented f) (codeAt k) z =
      joinB (f x) (joinB h (digest n k h x)) := of_decide_eq_true hw
  have hmatch := (row_value f n k z hw'.1 hk).symm.trans hw'.2
  obtain ⟨hfz,he⟩ := join_injective hmatch
  obtain ⟨hhz,hd⟩ := join_injective he
  rw [hhz] at hd
  have hl : (z.take n).length = n := by
    rw [List.length_take,hw'.1,Nat.min_eq_left (Nat.le_pow (by decide))]
  simp only [call,verified,proposal,unary_length,decide_eq_true_eq]
  rw [if_pos (show (z.take n).length = n ∧ f (z.take n) = f x ∧
    digest n k h (z.take n) = digest n k h x from ⟨hl,hfz,hd⟩)]
  change valid (z.take n) = true
  cases ht : z.take n with
  | nil => rw [ht,List.length_nil] at hl; omega
  | cons _ _ => rfl

private theorem scale_sum (n b : Nat) (f : Bits → Nat) :
    b * W n f = W n (fun x => b * f x) := by
  unfold W
  induction words n <;> simp [*,Nat.mul_add]

/-- Every failure of the checked recovery implies a failure of keyed
inversion on every choice of the unused padding. -/
private theorem recover_count (f : Bits → Bits) (A : Keys.KeyAttack) (l n k b : Nat)
    (hn : 0 < n) (hk : k ≤ n^3) (hb : n^3 = n + (seedLen n + b)) :
    2^b * W n (error f (verified f A) l n k) ≤
      W (n^3) (Amp.failures (Keys.row (augmented f) (codeAt k))
        (Keys.applyKey A (codeAt k)) l (n^3)) := by
  rw [scale_sum]
  conv =>
    rhs
    arg 1
    rw [hb]
  rw [W_split]
  apply W_mono
  intro x hx
  rw [error,scale_sum,W_split]
  apply W_mono
  intro h hh
  rw [← W_const]
  apply W_mono
  intro p hp
  have hlen : (x ++ (h ++ p)).length = n^3 := by
    rw [List.length_append,List.length_append,hx,hh,hp,← hb]
  unfold Amp.failures
  rw [← sum_map_indicator]
  apply W_mono (tapeLen l n)
  intro r _
  cases hw : wins (Keys.row (augmented f) (codeAt k)) (Keys.applyKey A (codeAt k))
      (n^3) r (Keys.row (augmented f) (codeAt k) (x ++ (h ++ p))) with
  | false =>
    simp only [Bool.not_false,if_true]
    split <;> decide
  | true => simp only [recovered hn hk hx hh hlen hw,if_true,Nat.zero_le]

private theorem transfer_count (f : Bits → Bits) (A : Keys.KeyAttack) (d l n k : Nat)
    (hn : 3 ≤ n) (hk : k ≤ 2*n)
    (h : (n^3)^d * W (n^3) (Amp.failures (Keys.row (augmented f) (codeAt k))
        (Keys.applyKey A (codeAt k)) l (n^3)) ≤ trials l (n^3)) :
    n^d * W n (error f (verified f A) l n k) ≤ 2^n * mass l n := by
  have hroom : n + seedLen n ≤ n^3 := by
    have hn2 : n ≤ n^2 := Nat.le_pow (by decide)
    have hseed : seedLen n = 2*n^2 := by
      rw [seedLen,Nat.pow_two]; ac_rfl
    have hmul := Nat.mul_le_mul_left (n^2) hn
    rw [Nat.pow_succ n 2,hseed]
    omega
  let b := n^3 - (n + seedLen n)
  have hb : n^3 = n + (seedLen n + b) := by unfold b; omega
  have hk' : k ≤ n^3 := by
    have hmul := Nat.mul_le_mul_left (2*n) (show 1 ≤ n by omega)
    unfold seedLen at hroom
    rw [Nat.mul_comm n (2*n)] at hroom
    omega
  have hc := recover_count f A l n k b (by omega) hk' hb
  have ht : trials l (n^3) = 2^b * (2^n * mass l n) := by
    unfold trials mass tapeLen
    simp only [← Nat.pow_add]
    congr 1
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^b by exact Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm,← ht]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_pow (by decide)) d) hc) h

/-- One verified polynomial-time recovery algorithm works on unboundedly
many common intervals. At every length in each interval every level up to
2n has the stated average failure bound over x, the matrix, and the coins. -/
theorem recovery_bands {f : Bits → Bits} (hf : Poly f) (h : ¬ExistsOWF)
    (d q : Nat) (hq : 1 ≤ q) :
    ∃ B : Recover, Poly B ∧ (∀ n j y h u r, (call B n j y h u r).length ≤ n) ∧
      Sound f B ∧ ∃ l : Nat, ∀ M : Nat, ∃ m : Nat, M ≤ m ∧
        ∀ n : Nat, m ≤ n → n ≤ m^q →
          ∀ k : Nat, k ≤ 2*n → n^d * W n (error f B l n k) ≤ 2^n * mass l n := by
  obtain ⟨A,hA,l,hgood⟩ := Keys.good_keys (augmented_poly hf) h d (q*3) (by omega)
  refine ⟨verified f A,verified_poly hf hA,verified_length f A,verified_sound f A,l,fun M => ?_⟩
  obtain ⟨m,hm,hkeys⟩ := hgood (max M 3)
  refine ⟨m,by omega,fun n hn htop k hk => transfer_count f A d l n k (by omega) hk ?_⟩
  have hcube : n^3 ≤ m^(q*3) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left htop _
  apply hkeys (n^3) (Nat.le_trans hn (Nat.le_pow (by decide))) hcube
  apply Nat.le_trans (Keys.codeAt_size k)
  have hth : 3 ≤ n := by omega
  have hmul := Nat.mul_le_mul_left n hth
  apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.le_pow (by decide : 0 < 3)) 2)
  rw [Nat.pow_two]
  omega

theorem recovery {f : Bits → Bits} (hf : Poly f) (h : ¬ExistsOWF) (d : Nat) :
    ∃ B : Recover, Poly B ∧ (∀ n j y h u r, (call B n j y h u r).length ≤ n) ∧
      Sound f B ∧ ∃ l : Nat, ∀ M : Nat, ∃ n : Nat, M ≤ n ∧
        ∀ k : Nat, k ≤ 2*n → n^d * W n (error f B l n k) ≤ 2^n * mass l n := by
  obtain ⟨B,hB,hlen,hs,l,hbands⟩ := recovery_bands hf h d 1 (by decide)
  refine ⟨B,hB,hlen,hs,l,fun M => ?_⟩
  obtain ⟨m,hm,hgood⟩ := hbands M
  exact ⟨m,hm,hgood m (Nat.le_refl _) (by simp)⟩

end OWF.IL
