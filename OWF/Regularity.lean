import OWF.Peaks

/-! One simulation constant for all later threshold values.
Both the solver and the universal reduction recover their work limits
from the actual inputs. Their code is independent of the clock exponent. -/

namespace OWF.Univ

private abbrev Arg := (Bits × Bits × Bits) × Bits

/-- The tape field pairs a trial prefix with a full tape. Its second
component determines the interpreter clock, and the first determines
how much of the second to pass to the simulated program. -/
private def runPrefix : Trial := fun p =>
  let tape := sndB p.1.2.2
  let len := (fstB p.1.2.2).length
  VM.eval (unary tape.length,p.2,request p.1.1 p.1.2.1 (tape.take len))

private theorem runPrefix_poly : Poly runPrefix := by
  have hs : Poly (fun p : Arg => p.1.2.2) := Poly.snd.comp (Poly.snd.comp Poly.fst)
  have ht := poly_sndB.comp hs
  have hr := Poly.take.comp ((poly_fstB.comp hs).pair ht)
  exact VM.poly_eval.comp ((Poly.size.comp ht).pair (Poly.snd.pair
    ((Poly.fst.comp Poly.fst).joinB ((Poly.fst.comp (Poly.snd.comp Poly.fst)).joinB hr))))

private def tagTrial (A : Attack) : Trial :=
  fun p => A (p.1.1,p.1.2.1,joinB p.2 p.1.2.2)

private theorem tagTrial_poly {A : Attack} (ha : Poly A) : Poly (tagTrial A) :=
  ha.comp ((Poly.fst.comp Poly.fst).pair ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair
    (Poly.snd.joinB (Poly.snd.comp (Poly.snd.comp Poly.fst)))))

private theorem tagTrial_correct (f : Bits → Bits) (A : Attack)
    (m j : Nat) (r y : Bits) (hj : j ≤ r.length)
    (h : wins f A m (joinB (unary j) r) y = true) :
    wins f (tapeSearch f (tagTrial A)) m r y = true :=
  scan_correct f (tagTrial A) (fun _ => r.length) m j y r hj
    (of_decide_eq_true h).1 (of_decide_eq_true h).2

/-- This single attack subsumes each solver on tapes matching its budget. -/
def flexibleSolver := tapeSearch universal (tagTrial (scan universal runPrefix id))

theorem poly_flexibleSolver : Poly flexibleSolver :=
  poly_tapeSearch universal_poly (tagTrial_poly
    (poly_scan universal_poly runPrefix_poly (UPoly.len Poly.ident)))

theorem flexibleSolver_correct (n k : Nat) (r y : Bits) (hn : 0 < n)
    (hr : r.length = coins k n) (hw : wins universal (solver k) n r y = true) :
    wins universal flexibleSolver n r y = true := by
  obtain ⟨j,hj,he⟩ := scan_sound universal (withPrefix k) (coins k) n y r hw hn
  have hv := of_decide_eq_true hw
  change (solver k (unary n,y,r)).length = n ∧ universal (solver k (unary n,y,r)) = y at hv
  unfold solver at hv
  rw [he] at hv
  simp only [withPrefix,unary_length] at hv
  have hv' : wins universal (programs k) n (r.take j) y = true := decide_eq_true hv
  obtain ⟨i,hi,he'⟩ := scan_sound universal (simulate k) id n y (r.take j) hv' hn
  unfold programs at hv
  rw [he'] at hv
  apply tagTrial_correct universal _ n j _ _ (by omega)
  have hs := scan_correct universal runPrefix id n i y (joinB (unary j) r) hi
  simp only [runPrefix,fstB_joinB,sndB_joinB,unary_length,hr] at hs
  simp only [simulate,unary_length] at hv
  exact hs hv.1 hv.2

/-- Take both the trial challenge length and the simulated tape length
from input fields, instead of fixing their relationship in the code. -/
private def variableAttempt (A : Attack) (i : Nat) : Trial := fun p =>
  let m := p.1.1.length
  let n := p.2.length
  let a := offset i m
  let b := n - (a+m)
  let tape := sndB p.1.2.2
  let dummy := tape.take a ++ unary m ++ (tape.drop a).take b
  let r := ((tape.drop a).drop b).take (fstB p.1.2.2).length
  let y := replace VM.eval i m p.1.2.1 dummy
  slice i m (A (unary n,y,r))

private theorem variableAttempt_poly {A : Attack} (ha : Poly A) (i : Nat) :
    Poly (variableAttempt A i) := by
  have hm : UPoly (fun p : Arg => p.1.1.length) := UPoly.len (Poly.fst.comp Poly.fst)
  have hn : UPoly (fun p : Arg => p.2.length) := UPoly.len Poly.snd
  have hs : Poly (fun p : Arg => p.1.2.2) := Poly.snd.comp (Poly.snd.comp Poly.fst)
  have ht := poly_sndB.comp hs
  have hoff := poly_offset (UPoly.const i) hm
  have hb := hn.sub (hoff.add hm)
  have left := Poly.take.comp (Poly.pair hoff ht)
  have rest := Poly.drop.comp (Poly.pair hoff ht)
  have right := Poly.take.comp (Poly.pair hb rest)
  have hd := Poly.append.comp ((Poly.append.comp (Poly.pair left hm)).pair right)
  have hr := Poly.take.comp ((poly_fstB.comp hs).pair (Poly.drop.comp (Poly.pair hb rest)))
  have hy := (poly_replace VM.poly_eval VM.eval_length).comp
    (Poly.pair (Poly.const (unary i)) (Poly.pair hm
      ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair hd)))
  simp only [unary_length] at hy hr
  exact poly_slice (UPoly.const i) hm (ha.comp (Poly.pair hn (hy.pair hr)))

private theorem flexible_trial {f : Bits → Bits} (A : Attack) (k i m n : Nat)
    (r y : Bits) (hlen : n + coins k n ≤ r.length)
    (h : let z := attemptAt A k i ((unary m,y,r),unary n)
         z.length = m ∧ f z = y) :
    wins f (tapeSearch f (tagTrial (tapeSearch f (variableAttempt A i)))) m r y = true := by
  apply tagTrial_correct f _ m (coins k n) _ _ (by omega)
  let s := joinB (unary (coins k n)) r
  have hs : n ≤ s.length := by simp only [s,joinB_length]; omega
  have hh := scan_correct f (variableAttempt A i) (fun _ => s.length) m n y s hs
  simp only [variableAttempt,s,fstB_joinB,sndB_joinB,unary_length] at hh
  simp only [attemptAt,unary_length] at h
  exact hh h.1 h.2

/-- Uniformity in both clock exponents. No code or minimum length
depends on k or l. -/
theorem flexible_reduce {f : Bits → Bits} (hf : Poly f) :
    ∃ B : Attack, Poly B ∧ ∃ p M : Nat, 1 ≤ p ∧
      ∀ m n k l : Nat, M ≤ m → (m+2)^p ≤ n → n + coins k n ≤ coins l m →
        successes universal (solver k) k n * trials l m ≤ successes f B l m * trials k n := by
  obtain ⟨row,t,he⟩ := VM.eval_complete (VM.compile hf)
  obtain ⟨M,hM⟩ := offset_bound row
  let p := t+8
  let B := tapeSearch f (tagTrial (tapeSearch f (variableAttempt flexibleSolver row)))
  have hB : Poly B := poly_tapeSearch hf (tagTrial_poly
    (poly_tapeSearch hf (variableAttempt_poly poly_flexibleSolver row)))
  refine ⟨B,hB,p,max row M,by unfold p; omega,fun m n k l hm hn htape => ?_⟩
  have room := Nat.le_trans (hM m (by omega))
    (Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < m+2) (by unfold p; omega : 8 ≤ p)) hn)
  have hlarge : m+2 ≤ n := Nat.le_trans (Nat.le_pow (by unfold p; omega)) hn
  let a := offset row m
  let b := n - (a + m)
  let c := coins l m - (a+b+coins k n)
  have hbox : a + m + b = n := Nat.add_sub_of_le room
  have hc : coins l m = a + b + coins k n + c := by unfold c; omega
  apply slice_transfer_scaled f universal (solver k) B k l n m a b c hbox.symm hc
  intro x u v r s hx hu hv hr hs hw
  have fits (z : Bits) (hz : z.length = m) : VM.eval (unary n,unary row,z) = f z :=
    he z n (by rw [hz]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega)
      (by unfold p; omega : t ≤ p)) hn)
  have hgood := trial_correct f flexibleSolver k row m n (by omega) (by omega) fits
    x u v r s hx hu hv hr room (flexibleSolver_correct n k r _ (by omega) hr hw)
  have hlen : n + coins k n ≤ (u ++ v ++ r ++ s).length := by
    simp only [List.length_append]; omega
  exact flexible_trial flexibleSolver k row m n _ _ hlen hgood

private theorem at_threshold (n : Nat) :
    threshold n = n+1 ∨
      trials (threshold n) n < 2 * successes universal (solver (threshold n)) (threshold n) n := by
  unfold threshold
  cases h : List.find? _ _ with
  | none => exact .inl rfl
  | some j =>
    have hwin := List.find?_some h
    exact .inr (of_decide_eq_true hwin)

/-- Between widely separated input lengths the earlier threshold budget
is at most a fixed power of the later one times a polynomial in the later
length. This includes the sentinel and all zero-clock cases. -/
theorem regularity :
    ∃ p C : Nat, 1 ≤ p ∧ 1 ≤ C ∧ ∀ m n : Nat, (m+2)^p ≤ n →
      (m+2)^(threshold m) ≤ (n+2)^(C*(threshold n+1)) := by
  obtain ⟨B,hB,p,M,hp,hred⟩ := flexible_reduce universal_poly
  obtain ⟨D,N,hclock⟩ := uniform_clock hB 0
  let C := max 1 (max (2*D) (max M N))
  refine ⟨p,C,hp,by unfold C; omega,fun m n hfit => ?_⟩
  have hmn : m ≤ n := Nat.le_trans (by omega) (Nat.le_trans (Nat.le_pow hp) hfit)
  have hbase := Nat.pow_le_pow_left (show m+2 ≤ n+2 by omega) (threshold m)
  have hbasic : threshold m ≤ m+1 := threshold_bound _
  have hlarge : C ≤ C*(threshold n+1) := Nat.le_mul_of_pos_right _ (by omega)
  by_cases hm : max M N ≤ m
  · rcases at_threshold n with hsent | hw
    · apply Nat.le_trans hbase
      apply Nat.pow_le_pow_right (by omega)
      exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (show 0 < C by unfold C; omega))
    obtain ⟨a,ha,hround,hsmall⟩ := round_power m n hmn
    let j := a*(threshold n+1)
    have hj : 1 ≤ j := Nat.mul_pos ha (by omega)
    have hsize : n + coins (threshold n) n ≤ coins (j*(0+2)) m := by
      apply Nat.le_trans (tape_budget _ hround)
      apply Nat.pow_le_pow_right (by omega)
      unfold j
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      omega
    have ht := hred m n _ _ (by omega) hfit hsize
    have hwin := transfer_strict
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) ht hw
    have hlow := hclock j m hj (by omega) hwin
    apply Nat.le_trans (Nat.pow_le_pow_right (by omega) hlow)
    rw [show j*D = a*(D*(threshold n+1)) by unfold j; ac_rfl, Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left hsmall _)
    rw [← Nat.pow_mul, ← Nat.mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by unfold C; omega))
  · apply Nat.le_trans hbase
    exact Nat.pow_le_pow_right (by omega) (Nat.le_trans (by unfold C; omega) hlarge)

end OWF.Univ
