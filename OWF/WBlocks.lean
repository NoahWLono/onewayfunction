import OWF.UArith

namespace OWF.Amp

/-- Keep the last candidate whose power fits within n. -/
private def scan (w n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if (i+1)^(w+2) ≤ n then i+1 else scan w n i

/-- Integer floor of the (w+2)-th root. Testing candidates up to n suffices. -/
def base (w n : Nat) : Nat := scan w n n

private theorem scan_bound (w n i : Nat) : scan w n i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl 0
  | succ i ih => rw [scan]; split <;> omega

private theorem scan_fits (w n i : Nat) : (scan w n i)^(w+2) ≤ n := by
  induction i with
  | zero => simp [scan, Nat.zero_pow]
  | succ i ih =>
    rw [scan]
    split
    · assumption
    · exact ih

private theorem scan_max (w n m i : Nat) (hm : m ≤ i) (h : m^(w+2) ≤ n) :
    m ≤ scan w n i := by
  induction i with
  | zero => exact Nat.le_trans hm (Nat.zero_le _)
  | succ i ih =>
    rw [scan]
    split
    · exact hm
    · next hn =>
      have hne : m ≠ i+1 := fun e => hn (e ▸ h)
      exact ih (by omega)

theorem base_spec (w n : Nat) :
    (base w n)^(w+2) ≤ n ∧ n < (base w n + 1)^(w+2) := by
  refine ⟨scan_fits w n n, ?_⟩
  apply Nat.lt_of_not_ge
  intro h
  have hle : base w n + 1 ≤ n := Nat.le_trans (Nat.le_pow (by omega)) h
  have hbad : base w n + 1 ≤ base w n := scan_max w n _ n hle h
  omega

theorem base_eq (w m n : Nat) (h : m^(w+2) ≤ n) (h' : n < (m+1)^(w+2)) :
    base w n = m := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro he
    exact Nat.not_le_of_lt h' (Nat.le_trans (Nat.pow_le_pow_left he _) (base_spec w n).1)
  · exact scan_max w n m n (Nat.le_trans (Nat.le_pow (by omega)) h) h

theorem cover (w N n : Nat) (hn : N^(w+2) ≤ n) :
    ∃ m, N ≤ m ∧ m^(w+2) ≤ n ∧ n < (m+1)^(w+2) :=
  ⟨base w n, scan_max w n N n (Nat.le_trans (Nat.le_pow (by omega)) hn) hn, base_spec w n⟩

private def scanStep (w : Nat) (p : Bits × Bits × Bits) : Bits :=
  let j := p.2.1.length + 1
  if decide (j^(w+2) ≤ p.1.length) then unary j else p.2.2

private theorem scanStep_poly (w : Nat) : Poly (scanStep w) := by
  have hj : UPoly (fun p : Bits × Bits × Bits => p.2.1.length + 1) :=
    (UPoly.len (Poly.fst.comp Poly.snd)).add (UPoly.const 1)
  exact Poly.branch ((hj.pow (w+2)).le (UPoly.len Poly.fst)) hj (Poly.snd.comp Poly.snd)

private theorem scan_indexed (w : Nat) (x : Bits) (i : Nat) :
    indexed (scanStep w) x [] i = unary (scan w x.length i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [indexed, scanStep, ih, unary_length, decide_eq_true_eq, scan]
    split <;> rfl

theorem poly_base (w : Nat) : UPoly (fun x : Bits => base w x.length) := by
  have hl : UPoly (fun x : Bits => x.length) := UPoly.len Poly.ident
  have h := poly_indexed hl (Poly.const []) hl (scanStep_poly w) (by
    intro x i hi
    rw [scan_indexed, unary_length]
    exact Nat.le_trans (scan_bound w _ i) hi)
  simpa only [UPoly, base, scan_indexed] using h

end OWF.Amp
