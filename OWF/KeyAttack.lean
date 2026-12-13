import OWF.KeyDefs

namespace OWF.Keys

private abbrev Request := Bits × Bits × Bits × Bits

/-- Use the key and challenge to recreate the target. For each possible
    original length, the attack sees precisely its prescribed tape prefix. -/
private def guess (A : Attack) (k : Nat) (q : Request × Bits) : Bits :=
  (A (q.2, joinB q.1.1 q.1.2.2.1, q.1.2.2.2.take (coins k q.2.length))).take q.1.2.1.length

private theorem poly_guess {A : Attack} (ha : Poly A) (k : Nat) : Poly (guess A k) := by
  have hc : UPoly (fun q : Request × Bits => coins k q.2.length) :=
    ((UPoly.len Poly.snd).add (UPoly.const 2)).pow k
  have hr : Poly (fun q : Request × Bits => q.1.2.2.2.take (coins k q.2.length)) := by
    simpa only [unary_length] using Poly.take.comp
      (Poly.pair hc (Poly.snd.comp (Poly.snd.comp (Poly.snd.comp Poly.fst))))
  have hy : Poly (fun q : Request × Bits => joinB q.1.1 q.1.2.2.1) :=
    (Poly.fst.comp Poly.fst).joinB (Poly.fst.comp (Poly.snd.comp (Poly.snd.comp Poly.fst)))
  exact Poly.take.comp ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair
    (ha.comp (Poly.snd.pair (hy.pair hr))))

private def update (F : Bits × Bits → Bits) (A : Attack) (k : Nat)
    (p : Request × Bits × Bits) :=
  let z := guess A k (p.1,p.2.1)
  if decide (z.length = p.1.2.1.length ∧ F (p.1.1,z) = p.1.2.2.1) then z else p.2.2

private theorem poly_update {F : Bits × Bits → Bits} (hf : Poly F)
    {A : Attack} (ha : Poly A) (k : Nat) : Poly (update F A k) := by
  have hz : Poly (fun p : Request × Bits × Bits => guess A k (p.1,p.2.1)) :=
    (poly_guess ha k).comp (Poly.fst.pair (Poly.fst.comp Poly.snd))
  have m : UPoly (fun p : Request × Bits × Bits => p.1.2.1.length) :=
    UPoly.len (Poly.fst.comp (Poly.snd.comp Poly.fst))
  have hl := (UPoly.len hz).eq m
  have he := Poly.eqB.comp ((hf.comp ((Poly.fst.comp Poly.fst).pair hz)).pair
    (Poly.fst.comp (Poly.snd.comp (Poly.snd.comp Poly.fst))))
  unfold update
  simpa only [Bool.decide_and] using Poly.branch (hl.conj he) hz (Poly.snd.comp Poly.snd)

private theorem update_bound (F : Bits × Bits → Bits) (A : Attack) (k : Nat)
    (p : Request) (i : Nat) : (indexed (update F A k) p [] i).length ≤ p.2.1.length := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    simp only [indexed, update, decide_eq_true_eq]
    split
    · next h => exact Nat.le_of_eq h.1
    · exact ih

private theorem update_wins (F : Bits × Bits → Bits) (A : Attack) (k : Nat)
    (p : Request) (n : Nat) (hl : (guess A k (p,unary n)).length = p.2.1.length)
    (he : F (p.1,guess A k (p,unary n)) = p.2.2.1) (i : Nat) (hi : n < i) :
    (indexed (update F A k) p [] i).length = p.2.1.length ∧
      F (p.1,indexed (update F A k) p [] i) = p.2.2.1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    simp only [indexed, update, decide_eq_true_eq]
    split
    · next h => exact h
    · next h =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact False.elim (h ⟨hl,he⟩)
      · exact ih hlt

private theorem coin_bound (k m n : Nat) (h : n < (m+1)^2) :
    coins k n ≤ coins (2*k) m := by
  unfold coins
  rw [Nat.pow_mul]
  apply Nat.pow_le_pow_left
  rw [Nat.pow_two, Nat.succ_mul, Nat.mul_succ]
  rw [Nat.pow_two] at h
  omega

private theorem extract {F : Bits × Bits → Bits} {m n : Nat} {a x z : Bits}
    (hlo : m^2 ≤ n) (hhi : n < (m+1)^2)
    (hz : z.length = n) (he : packed F z = joinB a (row F a x)) :
    (z.take m).length = m ∧ F (a,z.take m) = row F a x := by
  simp only [packed,hz,Amp.base_eq 0 m n hlo hhi] at he
  have ha : fstB (z.drop m) = a := by simpa using congrArg fstB he
  have hm : m ≤ n := Nat.le_trans (Nat.le_pow (by decide)) hlo
  exact ⟨by rw [List.length_take, hz, Nat.min_eq_left hm],
    by simpa only [sndB_joinB, ha] using congrArg sndB he⟩

/-- The attack on a known key tries all candidate original lengths.
    It preserves every success for the correct length on every extension
    of the original random tape. -/
theorem reduce {F : Bits × Bits → Bits} (hf : Poly F) {A : Attack} (ha : Poly A) (k : Nat) :
    ∃ B : KeyAttack, Poly B ∧ ∃ l : Nat, ∀ m n, m^2 ≤ n → n < (m+1)^2 →
    coins k n ≤ coins l m ∧ ∀ a x p r s : Bits,
      x.length = m → (x ++ joinB a p).length = n → r.length = coins k n →
      wins (packed F) A n r (packed F (x ++ joinB a p)) = true →
      wins (row F a) (applyKey B a) m (r++s) (row F a x) = true := by
  let B : KeyAttack := fun p => indexed (update F A k) p [] ((p.2.1.length+1)^2)
  have hm : UPoly (fun p : Request => p.2.1.length) := UPoly.len (Poly.fst.comp Poly.snd)
  have hb : Poly B := poly_indexed ((hm.add (UPoly.const 1)).pow 2)
    (Poly.const []) hm (poly_update hf ha k) (fun p i _ => update_bound F A k p i)
  refine ⟨B,hb,2*k,fun m n hlo hhi => ⟨coin_bound _ _ _ hhi,?_⟩⟩
  intro a x p r s hx hz hr hw
  rw [packed_eq F a x p m n hx hz hlo hhi] at hw
  obtain ⟨hl,he⟩ := of_decide_eq_true hw
  have hv := extract hlo hhi hl he
  let q : Request := (a,unary m,row F a x,r++s)
  have hg : guess A k (q,unary n) =
      (A (unary n, joinB a (row F a x),r)).take m := by
    simp only [guess, q, unary_length, ← hr, List.take_left]
  have h0 := update_wins F A k q n (by rw [hg]; simpa only [q, unary_length] using hv.1)
    (by rw [hg]; exact hv.2) _ hhi
  apply decide_eq_true
  simpa only [applyKey, B, q, row, unary_length] using h0

end OWF.Keys
