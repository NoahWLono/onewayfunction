import OWF.Bands

/-! A criterion using the largest value of the threshold budget so far.
The reduction uses one fixed algorithm even when the polynomial exponent
relating two lengths varies from trial to trial. The available tape length
bounds both the search for a useful trial and the amount of randomness. -/

namespace OWF.Univ

/-- Uniformly search all lengths up to the supplied tape length.
This code does not take a tape exponent as an additional parameter. -/
def tapeSearch (f : Bits → Bits) (t : Trial) : Attack :=
  fun p => scan f t (fun _ => p.2.2.length) p

theorem poly_tapeSearch {f : Bits → Bits} {t : Trial}
    (hf : Poly f) (ht : Poly t) : Poly (tapeSearch f t) := by
  let step := fun p : (Bits × Bits × Bits) × Bits × Bits =>
    let z := t (p.1,p.2.1)
    if decide (z.length = p.1.1.length ∧ f z = p.1.2.1) then z else p.2.2
  have hz : Poly (fun p : (Bits × Bits × Bits) × Bits × Bits => t (p.1,p.2.1)) :=
    ht.comp (Poly.fst.pair (Poly.fst.comp Poly.snd))
  have hs : Poly step := by
    have hl := (UPoly.len hz).eq (UPoly.len (Poly.fst.comp Poly.fst))
    have he := Poly.eqB.comp ((hf.comp hz).pair (Poly.fst.comp (Poly.snd.comp Poly.fst)))
    unfold step
    simpa only [Bool.decide_and] using Poly.branch (hl.conj he) hz (Poly.snd.comp Poly.snd)
  apply poly_indexed (ticks := fun p : Bits × Bits × Bits => p.2.2.length + 1)
    (cap := fun p => p.1.length)
    ((UPoly.len (Poly.snd.comp Poly.snd)).add (UPoly.const 1))
    (Poly.const []) (UPoly.len Poly.fst) hs
  intro p i hi
  clear hi
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    simp only [indexed,step,decide_eq_true_eq]
    split
    · next h => exact Nat.le_of_eq h.1
    · simpa only [step, decide_eq_true_eq] using ih

/-- The same algorithm transfers success for every tape exponent that
provides enough room for the dummy input and the given attack's coins. -/
theorem reduce_adaptive {f : Bits → Bits} (hf : Poly f) (A : Attack) (ha : Poly A) (k : Nat) :
    ∃ B : Attack, Poly B ∧ ∃ p M : Nat, 1 ≤ p ∧
      ∀ m n l : Nat, M ≤ m → (m+2)^p ≤ n → n + coins k n ≤ coins l m →
        successes universal A k n * trials l m ≤ successes f B l m * trials k n := by
  obtain ⟨row,t,he⟩ := VM.eval_complete (VM.compile hf)
  obtain ⟨M,hM⟩ := offset_bound row
  let p := t+8
  let B := tapeSearch f (attemptAt A k row)
  refine ⟨B,poly_tapeSearch hf (poly_attempt ha k row),p,max row M,by unfold p; omega,
    fun m n l hm hn htape => ?_⟩
  have room := Nat.le_trans (hM m (by omega))
    (Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < m+2) (by unfold p; omega : 8 ≤ p)) hn)
  have hlarge : m+2 ≤ n := Nat.le_trans (Nat.le_pow (by unfold p; omega)) hn
  let a := offset row m
  let b := n - (a + m)
  let c := coins l m - (a+b+coins k n)
  have hbox : a + m + b = n := Nat.add_sub_of_le room
  have hc : coins l m = a + b + coins k n + c := by unfold c; omega
  apply slice_transfer_scaled f universal A B k l n m a b c hbox.symm hc
  intro x u v r s hx hu hv hr hs hw
  have fits (z : Bits) (hz : z.length = m) : VM.eval (unary n,unary row,z) = f z :=
    he z n (by rw [hz]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega)
      (by unfold p; omega : t ≤ p)) hn)
  have hgood := trial_correct f A k row m n (by omega) (by omega) fits
    x u v r s hx hu hv hr room hw
  have hlen : n ≤ (u ++ v ++ r ++ s).length := by
    simp only [List.length_append]; omega
  exact scan_correct f (attemptAt A k row) (fun _ => (u ++ v ++ r ++ s).length)
    m n (f x) _ hlen hgood.1 hgood.2

theorem threshold_bound (m : Nat) : threshold m ≤ m+1 := by
  unfold threshold
  cases h : List.find? _ _ with
  | none => exact Nat.le_refl _
  | some j => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))

/-- Round n+2 up to a power of m+2, paying at most one extra factor m+2. -/
theorem round_power (m n : Nat) (hm : m ≤ n) :
    ∃ a : Nat, 1 ≤ a ∧ n+2 ≤ (m+2)^a ∧ (m+2)^a ≤ (n+2)^2 := by
  have h (j : Nat) (hj : n+2 ≤ (m+2)^j) :
      ∃ a : Nat, 1 ≤ a ∧ n+2 ≤ (m+2)^a ∧ (m+2)^a ≤ (n+2)^2 := by
    induction j with
    | zero => rw [Nat.pow_zero] at hj; omega
    | succ j ih =>
      by_cases he : n+2 ≤ (m+2)^j
      · exact ih he
      · refine ⟨j+1,by omega,hj,?_⟩
        rw [Nat.pow_succ, Nat.pow_two]
        exact Nat.mul_le_mul (by omega) (by omega)
  exact h (n+2) (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by omega) _))

theorem tape_budget {m n a : Nat} (k : Nat) (h : n+2 ≤ (m+2)^a) :
    n + coins k n ≤ coins (a*(k+2)) m := by
  have hx : n ≤ (n+2)^(k+1) := Nat.le_trans (by omega) (Nat.le_pow (by omega))
  have hy : coins k n ≤ (n+2)^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold coins
  rw [Nat.pow_mul]
  apply Nat.le_trans _ (Nat.pow_le_pow_left h _)
  rw [Nat.pow_succ _ (k+1)]
  apply Nat.le_trans (Nat.add_le_add hx hy)
  rw [← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The compiled request costs at most a fixed power of the larger of
the input scale m+2 and the available tape scale (m+2)^a. -/
private theorem all_requests (k : Nat) :
    ∃ D : Nat, k+2 ≤ D ∧ ∀ a : Nat, 1 ≤ a → ∀ x r : Bits,
      r.length = coins (a*(k+2)) x.length →
      (request (unary x.length) (universal x) r).length + 2 ≤ (x.length+2)^(a*D) := by
  obtain ⟨d,hd⟩ := request_bound 0
  let D := d+(k+2)
  refine ⟨D+1,by unfold D; omega,fun a ha x r hr => ?_⟩
  have h0 := hd x [true] (by simp [coins])
  have h1 := Nat.le_trans h0 (Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (show d ≤ D by unfold D; omega) (Nat.le_mul_of_pos_left D ha)))
  have h2 : r.length ≤ (x.length+2)^(a*D) := by
    rw [hr]; exact Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left _ (by unfold D; omega))
  have h3 := Nat.le_trans (Nat.add_le_add h1 h2)
    (show (x.length+2)^(a*D) + (x.length+2)^(a*D) ≤ (x.length+2)^(a*(D+1)) from by
      rw [← Nat.mul_two, Nat.mul_succ a D, Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (by omega) (Nat.le_pow ha)))
  simp only [request,joinB_length,List.length_cons,List.length_nil] at h3 ⊢
  omega

/-- A single compiler constant C works at every positive scale a.
Only the solver's clock exponent changes. -/
theorem uniform_clock {A : Attack} (ha : Poly A) (k : Nat) :
    ∃ C N : Nat, ∀ a m : Nat, 1 ≤ a → N ≤ m →
      trials (a*(k+2)) m < 2 * successes universal A (a*(k+2)) m →
      threshold m ≤ a*C := by
  obtain ⟨i,e,he⟩ := VM.eval_complete (VM.compile (poly_decode ha))
  obtain ⟨D,hD,hreq⟩ := all_requests k
  let C := D*(e+1)
  have hle : k+2 ≤ C := Nat.le_trans hD (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨C,i,fun a m ha' hm hw => Nat.le_of_not_gt (fun hgt => ?_)⟩
  have hbound := threshold_bound m
  have hh := (threshold_gt (b := a*C) (by omega : a*C ≤ m)).mp hgt _ (Nat.le_refl _)
  have hkl := Nat.mul_le_mul_left a hle
  apply Nat.not_le_of_gt hw
  apply half_transfer universal A (solver (a*C)) _ _ m hkl _ hh
  intro x r s hx hr _ hwin
  have hsize := hreq a ha' x r (by rwa [hx])
  rw [hx] at hsize
  have hfit : ((request (unary m) (universal x) r).length + 2)^e ≤ coins (a*C) m := by
    apply Nat.le_trans (Nat.pow_le_pow_left hsize _)
    rw [← Nat.pow_mul, Nat.mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.le_succ e)))
  apply solver_finds m i (a*C) _ _ _ hm
  · rw [hr]; exact Nat.pow_le_pow_right (by omega) hkl
  · rw [he _ _ hfit,decode_request]
    exact of_decide_eq_true hwin

theorem transfer_strict {S T X Y : Nat} (hY : 0 < Y)
    (h : S*Y ≤ X*T) (hg : T < 2*S) : Y < 2*X := by
  apply Nat.lt_of_mul_lt_mul_right (a := T)
  rw [Nat.mul_comm Y T, Nat.mul_assoc]
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hg hY)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

/-- At any sufficiently large successful length n, every earlier challenge
fitting the selected row admits a threshold budget polynomial in n.
No single tape exponent need cover all of these earlier lengths. -/
theorem adaptive_bound {A : Attack} (ha : Poly A) (k : Nat) :
    ∃ p C : Nat, 1 ≤ p ∧ ∀ n m : Nat, (m+2)^p ≤ n →
      trials k n < 2 * successes universal A k n →
      (m+2)^(threshold m) ≤ (n+2)^C := by
  obtain ⟨B,hB,p,M,hp,hred⟩ := reduce_adaptive universal_poly A ha k
  obtain ⟨C,N,hclock⟩ := uniform_clock hB k
  refine ⟨p,max (2*C) (max M N),hp,fun n m hfit hw => ?_⟩
  have hmn : m ≤ n := Nat.le_trans (by omega) (Nat.le_trans (Nat.le_pow hp) hfit)
  by_cases hm : max M N ≤ m
  · obtain ⟨a,ha',hround,hsmall⟩ := round_power m n hmn
    have ht := hred m n (a*(k+2)) (by omega) hfit (tape_budget k hround)
    have hwin := transfer_strict
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) ht hw
    have hlow := hclock a m ha' (by omega) hwin
    apply Nat.le_trans (Nat.pow_le_pow_right (by omega) hlow)
    rw [Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left hsmall _)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  · have := threshold_bound m
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega : m+2 ≤ n+2) _)
      (Nat.pow_le_pow_right (by omega) (by omega))

/-- A single peak in the entire prefix suffices if its clock budget
outgrows every polynomial in the endpoint of the prefix. -/
theorem prefix_peaks_iff :
    (∀ b : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ t : Nat, t ≤ n ∧ (n+2)^b < (t+2)^(threshold t)) ↔ ExistsOWF := by
  constructor
  · intro h
    apply fixed_clocks.mp
    intro k
    obtain ⟨p,C,hp,hbound⟩ := adaptive_bound (poly_solver k) k
    obtain ⟨M,hM⟩ := h ((2*p+2)*C)
    refine ⟨(M+2)^p,fun n hn => Nat.le_of_not_gt (fun hw => ?_)⟩
    obtain ⟨m,hm,hlo,hhi⟩ := cover p M n hp hn
    obtain ⟨t,ht,hpeak⟩ := hM m hm
    have hsmall := hbound n t
      (Nat.le_trans (Nat.pow_le_pow_left (by omega) p) hlo) hw
    have hn2 : n+2 ≤ (m+2)^(2*p+2) := by
      have hsq : m+3 ≤ (m+2)^2 := by
        rw [Nat.pow_two]
        have := Nat.mul_le_mul_left (m+2) (show 2 ≤ m+2 by omega)
        omega
      have hh := Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_left hsq p)
      rw [Nat.pow_add, Nat.pow_mul]
      exact Nat.le_trans (by omega : n+2 ≤ ((m+2)^2)^p * 2)
        (Nat.mul_le_mul_left _ (by omega))
    rw [Nat.pow_mul] at hpeak
    exact Nat.not_le.mpr hpeak (Nat.le_trans hsmall (Nat.pow_le_pow_left hn2 _))
  · intro h b
    obtain ⟨N,hN⟩ := divergence_iff.mpr h b
    refine ⟨N,fun n hn => ⟨n,Nat.le_refl _,?_⟩⟩
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (show 0 < n+2 by omega)
      (show b+1 ≤ threshold n from hN n hn))
    rw [Nat.pow_succ]
    have hx : 0 < (n+2)^b := Nat.pow_pos (by omega)
    have := Nat.mul_le_mul_left ((n+2)^b) (show 2 ≤ n+2 by omega)
    omega

end OWF.Univ
