import OWF.Codec
import OWF.Poly

/-!
An enumeration of all finite binary words indexed by a unary input length.
Digits are least significant first. Each increment changes the initial
run of true digits to false digits, then toggles the first false digit
or extends the word by a false digit.
-/

namespace OWF

private def nextWord : Bits → Bits
  | [] => [false]
  | false :: s => true :: s
  | true :: s => false :: nextWord s

private theorem nextWord_bound (s : Bits) :
    (nextWord s).length ≤ s.length + 1 := by
  induction s with
  | nil => simp [nextWord]
  | cons b s ih => cases b <;> simp [nextWord] <;> omega

private def leading : Bits → Nat
  | [] => 0
  | false :: _ => 0
  | true :: s => leading s + 1

private theorem leading_le (s : Bits) : leading s ≤ s.length := by
  induction s with
  | nil => simp [leading]
  | cons b s ih => cases b <;> simp [leading, ih]

private theorem leading_test (s : Bits) (i : Nat) (hi : i ≤ leading s) :
    (s.drop i).take 1 = [true] ↔ i < leading s := by
  induction s generalizing i with
  | nil => simp [leading]
  | cons b s ih =>
    cases b <;> cases i <;> simp [leading] at hi ⊢
    exact ih _ hi

/-- The carry register stores one zero for each true bit already seen. -/
private def carryStep (z : Bits × Bits) : Bits :=
  if decide ((z.1.drop z.2.length).take 1 = [true]) then false :: z.2 else z.2

private theorem carryStep_poly : Poly carryStep :=
  Poly.branch (Poly.eqB.comp
    ((Poly.take.comp ((Poly.const [true]).pair
      (Poly.drop.comp (Poly.snd.pair Poly.fst)))).pair (Poly.const [true])))
    (Poly.append.comp ((Poly.const [false]).pair Poly.snd)) Poly.snd

private theorem carry_inv (s : Bits) (i : Nat) :
    iterateBits carryStep s [] i = List.replicate (min i (leading s)) false := by
  induction i with
  | zero => simp [iterateBits]
  | succ i ih =>
    rw [iterateBits, carryStep]
    simp only [ih, List.length_replicate, decide_eq_true_eq,
      leading_test s _ (Nat.min_le_right _ _)]
    by_cases h : min i (leading s) < leading s
    · rw [if_pos h, show min (i+1) (leading s) = min i (leading s) + 1 by omega,
        List.replicate_succ]
    · rw [if_neg h, show min (i+1) (leading s) = min i (leading s) by omega]

private def carry (s : Bits) : Bits := List.replicate (leading s) false

private theorem carry_poly : Poly carry := by
  have h := Poly.loop Poly.ident (Poly.const []) Poly.ident carryStep_poly
    (fun s i _ => by
      rw [carry_inv, List.length_replicate]
      exact Nat.le_trans (Nat.min_le_right _ _) (leading_le s))
  simpa only [carry_inv, Nat.min_eq_right (leading_le _), carry] using h

private def toggle (s : Bits) : Bits :=
  if decide (s = []) then [false] else [true] ++ s.drop 1

private theorem toggle_poly : Poly toggle :=
  Poly.branch (Poly.eqB.comp (Poly.ident.pair (Poly.const []))) (Poly.const [false])
    (Poly.append.comp ((Poly.const [true]).pair
      (Poly.drop.comp ((Poly.const [false]).pair Poly.ident))))

private theorem nextWord_eq (s : Bits) :
    nextWord s = carry s ++ toggle (s.drop (carry s).length) := by
  induction s with
  | nil => simp [nextWord, carry, leading, toggle]
  | cons b s ih =>
    cases b with
    | false => simp [nextWord, carry, leading, toggle]
    | true =>
      rw [nextWord, ih]
      simp [carry, leading, List.replicate_succ]

private theorem nextWord_poly : Poly nextWord := by
  rw [funext nextWord_eq]
  exact Poly.append.comp (carry_poly.pair
    (toggle_poly.comp (Poly.drop.comp (carry_poly.pair Poly.ident))))

/-- Enumeration by length, then by little-endian binary value. -/
def codeAt : Nat → Bits
  | 0 => []
  | i+1 => nextWord (codeAt i)

theorem codeAt_length_le (i : Nat) : (codeAt i).length ≤ i := by
  induction i with
  | zero => simp [codeAt]
  | succ i ih =>
    rw [codeAt]
    exact Nat.le_trans (nextWord_bound _) (Nat.succ_le_succ ih)

theorem codeAt_poly : Poly (fun x : Bits => codeAt x.length) := by
  let step := fun (z : Bits × Bits) => nextWord z.2
  have eq (x : Bits) (i : Nat) : iterateBits step x [] i = codeAt i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterateBits, ih]; rfl
  have h := Poly.loop Poly.ident (Poly.const []) Poly.ident
    (show Poly step from nextWord_poly.comp Poly.snd)
    (fun x i hi => by rw [eq]; exact Nat.le_trans (codeAt_length_le i) hi)
  simpa only [eq] using h

private theorem codeAt_pair (i : Nat) :
    codeAt (i+i+1) = false :: codeAt i ∧ codeAt (i+i+2) = true :: codeAt i := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    have e : codeAt (i.succ + i.succ + 1) = false :: codeAt i.succ := by
      rw [show i.succ + i.succ + 1 = (i+i+2)+1 by omega, codeAt, ih.2]
      rfl
    exact ⟨e, by rw [codeAt, e]; rfl⟩

theorem codeAt_surj (s : Bits) : ∃ i : Nat, codeAt i = s := by
  induction s with
  | nil => exact ⟨0, rfl⟩
  | cons b s ih =>
    obtain ⟨i, rfl⟩ := ih
    cases b with
    | false => exact ⟨_, (codeAt_pair i).1⟩
    | true => exact ⟨_, (codeAt_pair i).2⟩

end OWF
