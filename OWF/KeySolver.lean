import OWF.KeyDefs

namespace OWF.Keys

/-! A single fixed-clock attack for all keys. The key is data for the
interpreter and verifier. No key-dependent program or clock is needed. -/

private abbrev KInput := Bits × Bits × Bits × Bits
private abbrev KTrial := KInput × Bits → Bits
private abbrev KState := KInput × Bits × Bits

private def step (F : Bits × Bits → Bits) (t : KTrial) (p : KState) : Bits :=
  let z := t (p.1, p.2.1)
  if decide (z.length = p.1.2.1.length ∧ F (p.1.1,z) = p.1.2.2.1) then z else p.2.2

private theorem poly_step {F : Bits × Bits → Bits} {t : KTrial} (hf : Poly F) (ht : Poly t) :
    Poly (step F t) := by
  have hz : Poly (fun p : KState => t (p.1,p.2.1)) :=
    ht.comp (Poly.fst.pair (Poly.fst.comp Poly.snd))
  have hu : Poly (fun p : KState => p.1.2.1) := Poly.fst.comp (Poly.snd.comp Poly.fst)
  have hy : Poly (fun p : KState => p.1.2.2.1) :=
    Poly.fst.comp (Poly.snd.comp (Poly.snd.comp Poly.fst))
  have hl := (UPoly.len hz).eq (UPoly.len hu)
  have he := Poly.eqB.comp ((hf.comp ((Poly.fst.comp Poly.fst).pair hz)).pair hy)
  unfold step
  simpa only [Bool.decide_and] using
    Poly.branch (hl.conj he) hz (Poly.snd.comp Poly.snd)

private def scan (F : Bits × Bits → Bits) (t : KTrial) (M : Nat → Nat) : KeyAttack :=
  fun p => indexed (step F t) p [] (M p.2.1.length + 1)

private theorem poly_scan {F : Bits × Bits → Bits} {t : KTrial} {M : Nat → Nat}
    (hf : Poly F) (ht : Poly t) (hM : UPoly (fun x : Bits => M x.length)) :
    Poly (scan F t M) := by
  have hu : Poly (fun p : KInput => p.2.1) := Poly.fst.comp Poly.snd
  have bound (p : KInput) (i : Nat) : (indexed (step F t) p [] i).length ≤ p.2.1.length := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      simp only [indexed, step, decide_eq_true_eq]
      split
      · next h => exact Nat.le_of_eq h.1
      · exact ih
  exact poly_indexed ((hM.comp hu).add (UPoly.const 1)) (Poly.const []) (UPoly.len hu)
    (poly_step hf ht) (fun p i _ => bound p i)

private theorem scan_finds (F : Bits × Bits → Bits) (t : KTrial) (M : Nat → Nat)
    (n i : Nat) (a y r : Bits) (hi : i ≤ M n)
    (h : let z := t ((a,unary n,y,r), unary i)
         z.length = n ∧ row F a z = y) :
    wins (row F a) (applyKey (scan F t M) a) n r y = true := by
  let p : KInput := (a, unary n, y, r)
  have valid (j : Nat) (hj : i < j) :
      (indexed (step F t) p [] j).length = n ∧
        row F a (indexed (step F t) p [] j) = y := by
    induction j with
    | zero => omega
    | succ j ih =>
      simp only [indexed, step, p, unary_length, decide_eq_true_eq]
      split
      · next he => exact he
      · next he =>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact ih hlt
        · exact False.elim (he h)
  simpa only [wins, applyKey, scan, unary_length, p, decide_eq_true_eq] using
    valid (M n + 1) (by omega)

private def simulate (c : Nat) : KTrial := fun p =>
  VM.eval (unary (coins c p.1.2.1.length),p.2,
    joinB p.1.1 (Univ.request p.1.2.1 p.1.2.2.1 p.1.2.2.2))

private theorem poly_simulate (c : Nat) : Poly (simulate c) := by
  have ha : Poly (fun p : KInput × Bits => p.1.1) := Poly.fst.comp Poly.fst
  have hu : Poly (fun p : KInput × Bits => p.1.2.1) := Poly.fst.comp (Poly.snd.comp Poly.fst)
  have hyr : Poly (fun p : KInput × Bits => p.1.2.2) := Poly.snd.comp (Poly.snd.comp Poly.fst)
  exact VM.poly_eval.comp (Poly.pair ((Univ.poly_coins c).comp hu)
    (Poly.snd.pair (ha.joinB (hu.joinB ((Poly.fst.comp hyr).joinB (Poly.snd.comp hyr))))))

private def withPrefix (F : Bits × Bits → Bits) (c : Nat) : KTrial := fun p =>
  scan F (simulate c) id (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.take p.2.length)

/-- Verify the first n+1 programs on all tape prefixes through the budget.
    Both searches retain a verified result once any attempt succeeds. -/
def solver (F : Bits × Bits → Bits) (c : Nat) : KeyAttack :=
  scan F (withPrefix F c) (coins c)

theorem poly_solver {F : Bits × Bits → Bits} (hf : Poly F) (c : Nat) : Poly (solver F c) := by
  apply poly_scan hf _ (Univ.poly_coins c)
  have ha : Poly (fun p : KInput × Bits => p.1.1) := Poly.fst.comp Poly.fst
  have hu : Poly (fun p : KInput × Bits => p.1.2.1) := Poly.fst.comp (Poly.snd.comp Poly.fst)
  have hyr : Poly (fun p : KInput × Bits => p.1.2.2) := Poly.snd.comp (Poly.snd.comp Poly.fst)
  have hp : Poly (scan F (simulate c) id) :=
    poly_scan hf (poly_simulate c) (UPoly.len Poly.ident)
  exact hp.comp (ha.pair (hu.pair ((Poly.fst.comp hyr).pair
    (Poly.take.comp (Poly.snd.pair (Poly.snd.comp hyr))))))

theorem solver_finds (F : Bits × Bits → Bits) (n i c : Nat) (a y r s : Bits)
    (hi : i ≤ n) (hr : r.length ≤ coins c n)
    (h : let z := VM.eval (unary (coins c n),unary i,joinB a (Univ.request (unary n) y r))
         z.length = n ∧ row F a z = y) :
    wins (row F a) (applyKey (solver F c) a) n (r ++ s) y = true := by
  apply scan_finds F (withPrefix F c) (coins c) n r.length a y (r++s) hr
  simp only [withPrefix, unary_length, List.take_left]
  apply of_decide_eq_true
  exact scan_finds F (simulate c) id n i a y r hi (by simpa only [simulate, unary_length] using h)

private def decode (B : KeyAttack) (z : Bits) :=
  let p := sndB z
  B (fstB z,fstB p,fstB (sndB p),sndB (sndB p))

private theorem poly_decode {B : KeyAttack} (hb : Poly B) : Poly (decode B) := by
  have hp := poly_fstB.pair ((poly_fstB.comp poly_sndB).pair (poly_sndB.comp poly_sndB))
  exact hb.comp (poly_fstB.pair (hp.comp poly_sndB))

private theorem decoded (B : KeyAttack) (a u y r : Bits) :
    decode B (joinB a (Univ.request u y r)) = B (a,u,y,r) := by
  simp [decode, Univ.request]

/-- The polynomial size bound on the encoded request is uniform in the key.
    We only need that the key length itself is no greater than n². -/
private theorem request_bound {F : Bits × Bits → Bits} (hf : Poly F) (l : Nat) :
    ∃ d : Nat, ∀ a x r : Bits, a.length ≤ x.length^2 → r.length = coins l x.length →
      (joinB a (Univ.request (unary x.length) (row F a x) r)).length + 2 ≤
        (x.length+2)^d := by
  have hp := Poly.fst.joinB ((Poly.size.comp Poly.snd).joinB
    (hf.joinB ((Univ.poly_coins l).comp Poly.snd)))
  obtain ⟨j, hj⟩ := hp.growth
  refine ⟨2*j, fun a x r ha hr => ?_⟩
  have hw : weight (a,x) ≤ (x.length+2)^2 := by
    simp only [weight_pair, weight_bits, Nat.pow_two, Nat.add_mul, Nat.mul_add] at *
    omega
  rw [Nat.pow_mul]
  apply Nat.le_trans _ (Nat.pow_le_pow_left hw j)
  simpa only [weight_bits, Univ.request, row, joinB_length, unary_length, hr] using hj (a,x)

/-- Fix one polynomial clock after choosing a polynomial-time attacker and
    its tape budget. The same clock works for every allowed key and input
    and for every continuation of the attacker's tape. -/
theorem dominates {F : Bits × Bits → Bits} (hf : Poly F) {B : KeyAttack} (hb : Poly B)
    (l : Nat) : ∃ c : Nat, l ≤ c ∧ ∃ N, ∀ n : Nat, N ≤ n → ∀ a x r s : Bits,
      2^a.length ≤ n^2 → x.length = n → r.length = coins l n →
      wins (row F a) (applyKey B a) n r (row F a x) = true →
      wins (row F a) (applyKey (solver F c) a) n (r++s) (row F a x) = true := by
  obtain ⟨i,e,he⟩ := VM.eval_complete (VM.compile (poly_decode hb))
  obtain ⟨d,hd⟩ := request_bound hf l
  let c := max l (d*e)
  refine ⟨c,Nat.le_max_left _ _,i,fun n hn a x r s ha hx hr hw => ?_⟩
  have hkey : a.length ≤ x.length^2 := by
    rw [hx]
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) ha
  have hl := hd a x r hkey (by rwa [hx])
  rw [hx] at hl
  have fit : ((joinB a (Univ.request (unary n) (row F a x) r)).length + 2)^e ≤ coins c n := by
    apply Nat.le_trans (Nat.pow_le_pow_left hl _)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  apply solver_finds F n i c _ _ _ _ hn
  · rw [hr]; exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  · rw [he _ _ fit, decoded]
    exact of_decide_eq_true hw

private theorem scan_sound (F : Bits × Bits → Bits) (t : KTrial) (M : Nat → Nat)
    (n : Nat) (a y r : Bits) (hn : 0 < n)
    (h : wins (row F a) (applyKey (scan F t M) a) n r y = true) :
    ∃ i, i ≤ M n ∧ scan F t M (a,unary n,y,r) = t ((a,unary n,y,r),unary i) := by
  let p : KInput := (a,unary n,y,r)
  have source (j : Nat) (hj : 0 < (indexed (step F t) p [] j).length) :
      ∃ i, i < j ∧ indexed (step F t) p [] j = t (p,unary i) := by
    induction j with
    | zero => simp [indexed] at hj
    | succ j ih =>
      simp only [indexed, step] at hj ⊢
      split
      · exact ⟨j, Nat.lt_succ_self _, rfl⟩
      · next hno =>
        rw [if_neg hno] at hj
        obtain ⟨i, hi, he⟩ := ih hj
        exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
  have he : (scan F t M p).length = n := (of_decide_eq_true h).1
  have hp : 0 < (scan F t M p).length := by rw [he]; exact hn
  simpa only [scan, p, unary_length, Nat.lt_succ_iff] using
    source (M p.2.1.length + 1) hp

/-- At positive input lengths, success is equivalent to the existence of
    a verified answer from one of the designated program and prefix pairs. -/
theorem solver_iff (F : Bits × Bits → Bits) (n c : Nat) (a y r : Bits) (hn : 0 < n) :
    wins (row F a) (applyKey (solver F c) a) n r y = true ↔
      ∃ i, i ≤ n ∧ ∃ j, j ≤ coins c n ∧
        let z := VM.eval (unary (coins c n),unary i,
          joinB a (Univ.request (unary n) y (r.take j)))
        z.length = n ∧ row F a z = y := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := scan_sound F (withPrefix F c) (coins c) n a y r hn h
    simp only [withPrefix, unary_length] at he
    have hv := of_decide_eq_true h
    unfold applyKey solver at hv
    rw [he] at hv
    obtain ⟨i,hi,ht⟩ := scan_sound F (simulate c) id n a y (r.take j) hn (decide_eq_true hv)
    rw [ht] at hv
    exact ⟨i,hi,j,hj,by simpa only [simulate, unary_length] using hv⟩
  · rintro ⟨i,hi,j,hj,hz⟩
    have h := solver_finds F n i c a y (r.take j) (r.drop j) hi
      (by rw [List.length_take]; omega) hz
    rwa [List.take_append_drop] at h

end OWF.Keys
