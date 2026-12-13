import OWF.UArith
import OWF.Security
import OWF.Growth

namespace OWF.Univ

/-- A candidate search receives the original instance, the shared random tape
and the current trial length in unary. -/
abbrev Trial := (Bits × Bits × Bits) × Bits → Bits

private abbrev Request := Bits × Bits × Bits

private def attempt (f : Bits → Bits) (t : Trial) (p : Request × Bits × Bits) : Bits :=
  let z := t (p.1, p.2.1)
  if decide (z.length = p.1.1.length ∧ f z = p.1.2.1) then z else p.2.2

private theorem attempt_poly {f : Bits → Bits} {t : Trial} (hf : Poly f) (ht : Poly t) :
    Poly (attempt f t) := by
  have hz : Poly (fun p : Request × Bits × Bits => t (p.1, p.2.1)) :=
    ht.comp (Poly.fst.pair (Poly.fst.comp Poly.snd))
  have hlen : UPoly (fun p : Request × Bits × Bits => p.1.1.length) :=
    UPoly.len (Poly.fst.comp Poly.fst)
  have hl := (UPoly.len hz).eq hlen
  have he := Poly.eqB.comp ((hf.comp hz).pair (Poly.fst.comp (Poly.snd.comp Poly.fst)))
  unfold attempt
  simpa only [Bool.decide_and] using
    Poly.branch (hl.conj he) hz (Poly.snd.comp Poly.snd)

private theorem attempt_bound (f : Bits → Bits) (t : Trial) (p : Request) (i : Nat) :
    (indexed (attempt f t) p [] i).length ≤ p.1.length := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    simp only [indexed, attempt, decide_eq_true_eq]
    split
    · next h => exact Nat.le_of_eq h.1
    · exact ih

private theorem attempt_valid (f : Bits → Bits) (t : Trial) (p : Request) (n : Nat)
    (hl : (t (p, unary n)).length = p.1.length) (he : f (t (p, unary n)) = p.2.1)
    (i : Nat) (hi : n < i) :
    (indexed (attempt f t) p [] i).length = p.1.length ∧
      f (indexed (attempt f t) p [] i) = p.2.1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    simp only [indexed, attempt, decide_eq_true_eq]
    split
    · next h => exact h
    · next h =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact ih hlt
      · exact False.elim (h ⟨hl, he⟩)

/-- Try every length from zero through M(m) on the same tape. -/
def scan (f : Bits → Bits) (t : Trial) (M : Nat → Nat) : Attack :=
  fun p => indexed (attempt f t) p [] (M p.1.length + 1)

theorem poly_scan {f : Bits → Bits} {t : Trial} {M : Nat → Nat}
    (hf : Poly f) (ht : Poly t) (hM : UPoly (fun x : Bits => M x.length)) :
    Poly (scan f t M) :=
  poly_indexed ((hM.comp Poly.fst).add (UPoly.const 1)) (Poly.const [])
    (UPoly.len Poly.fst) (attempt_poly hf ht) (fun p i _ => attempt_bound f t p i)

/-- After finding a correct preimage, every later iterate is also a correct
preimage, possibly a different one. -/
theorem scan_correct (f : Bits → Bits) (t : Trial) (M : Nat → Nat) :
    ∀ (m n : Nat) (y r : Bits), n ≤ M m →
      let z := t ((unary m,y,r),unary n)
      z.length = m → f z = y → wins f (scan f t M) m r y = true := by
  intro m n y r hn z hl he
  let p : Request := (unary m, y, r)
  have hz := attempt_valid f t p n (by simpa only [p, unary_length, z] using hl)
    he (M m + 1) (by omega)
  simpa only [wins, scan, unary_length, p, decide_eq_true_eq] using hz

/-- At positive length the initial empty register cannot be a winning
answer, so a successful scan must return one of the trials. -/
theorem scan_sound (f : Bits → Bits) (t : Trial) (M : Nat → Nat) (m : Nat) (y r : Bits)
    (h : wins f (scan f t M) m r y = true) (hm : 0 < m) :
    ∃ i, i ≤ M m ∧ scan f t M (unary m,y,r) = t ((unary m,y,r),unary i) := by
  let p : Request := (unary m,y,r)
  have fromTrial (k : Nat) (hk : 0 < (indexed (attempt f t) p [] k).length) :
      ∃ i, i < k ∧ indexed (attempt f t) p [] k = t (p, unary i) := by
    induction k with
    | zero => simp [indexed] at hk
    | succ k ih =>
      simp only [indexed, attempt] at hk ⊢
      split
      · exact ⟨k, Nat.lt_succ_self _, rfl⟩
      · next hn =>
        rw [if_neg hn] at hk
        obtain ⟨i, hi, he⟩ := ih hk
        exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
  have hlen : (scan f t M p).length = m := (of_decide_eq_true h).1
  have hp : 0 < (scan f t M p).length := by rw [hlen]; exact hm
  simpa only [p, scan, unary_length, Nat.lt_succ_iff] using
    fromTrial (M p.1.length + 1) hp

theorem search {f : Bits → Bits} {t : Trial} {M : Nat → Nat}
    (hf : Poly f) (ht : Poly t) (hM : UPoly (fun x : Bits => M x.length)) :
    ∃ B : Attack, Poly B ∧ ∀ (m n : Nat) (y r : Bits), n ≤ M m →
      let z := t ((unary m,y,r),unary n)
      z.length = m → f z = y → wins f B m r y = true :=
  ⟨scan f t M, poly_scan hf ht hM, scan_correct f t M⟩

/-- A single fixed polynomial tape length covers every trial, including
space for n auxiliary bits and the original attack's coins. -/
theorem tape_room (e k : Nat) :
    ∃ l, ∀ m n : Nat, n ≤ (m+2)^e → n + coins k n ≤ coins l m := by
  refine ⟨(e+2)*(k+1)+1, ?_⟩
  intro m n hn
  have base : n + 2 ≤ (m+2)^(e+2) := by
    have hp : 0 < (m+2)^e := Nat.pow_pos (by omega)
    have h4 : 4 ≤ (m+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ m+2) 2
    rw [Nat.pow_add]
    exact Nat.le_trans (by omega : n+2 ≤ (m+2)^e * 4) (Nat.mul_le_mul_left _ h4)
  have ha : n ≤ (n+2)^(k+1) := Nat.le_trans (by omega) (Nat.le_pow (Nat.succ_pos k))
  have hb : coins k n ≤ (n+2)^(k+1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  unfold coins
  rw [Nat.pow_succ, Nat.pow_mul]
  apply Nat.le_trans (Nat.add_le_add ha hb)
  rw [← Nat.mul_two]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left base _) (by omega)

end OWF.Univ
