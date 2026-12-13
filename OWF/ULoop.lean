import OWF.UTrace

namespace OWF.VM

/-- Execute the remaining iterations. The frame saved before entering the
body is recovered by the return instruction, so no frames accumulate across
successive iterations. -/
private theorem loop_run (body k x s : Bits) (acc : Nat → Bits) (t c u : Nat)
    (hcap : ∀ i, i ≤ t → (acc i).length ≤ c)
    (hbody : ∀ i, i < t → ∀ r, Runs (state body (joinB x (acc i)) r)
      (state (instr ret [] []) (acc (i+1)) r) u (u + r.length))
    (ticks : Bits) (i : Nat) (hi : i + ticks.length = t) :
    Runs (state (instr loop body k) ticks (joinB (acc i) (joinB x s)))
      (state k (acc t) s) (ticks.length * (u+2) + 1)
      (10 * (1 + body.length + k.length + (instr loop body k).length +
        (instr ret [] []).length + x.length + t + c + u) + s.length) := by
  induction ticks generalizing i with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hi
    subst i
    have hc := hcap t (Nat.le_refl _)
    apply (Runs.one (vmStep_loop_nil body k (acc t) x s)).widen
    · simp
    · simp only [Nat.max_le, state_length, joinB_length, List.length_nil]
      omega
  | cons b ts ih =>
    rw [List.length_cons] at hi
    have hic : i < t := by omega
    have hc := hcap i (by omega)
    have hc' := hcap (i+1) hic
    let r := joinB ts (joinB x (joinB (instr loop body k) s))
    have h₁ := Runs.one (vmStep_loop_cons body k ts (acc i) x s b)
    have h₂ := hbody i hic r
    have h₃ := Runs.one (vmStep_ret ts (acc (i+1)) x (instr loop body k) s)
    have h₄ := ih (i+1) (by omega)
    apply (((h₁.concat h₂).concat h₃).concat h₄).widen
    · rw [List.length_cons, Nat.succ_mul]
      omega
    · simp only [Nat.max_le, state_length, r, joinB_length, List.length_cons]
      omega

/-- The cap is used for the size proof. The compiled control flow computes
the initial value and the tick string once, then executes the compiled body
on the pair of the original input and the current accumulator. -/
theorem Compiles.iter {X : Type} [Represent X] {ticks init cap : X → Bits}
    {step : X × Bits → Bits} (ht : Compiles ticks) (hi : Compiles init) (hc : Compiles cap)
    (hs : Compiles step) (hb : ∀ x i, i ≤ (ticks x).length →
      (iterateBits step x (init x) i).length ≤ (cap x).length) :
    Compiles (fun x => iterateBits step x (init x) (ticks x).length) := by
  intro k
  obtain ⟨body, p, hp, hbody⟩ := hs (instr ret [] [])
  obtain ⟨tc, pt, hpt, htc⟩ := ht (instr loop body k)
  obtain ⟨ic, pi, hpi, hic⟩ := hi (instr swap [] tc)
  obtain ⟨_, pc, hpc, hcc⟩ := hc []
  let code := instr dup [] (instr dup [] ic)
  let u := fun n => p (2*n + 1 + pc n)
  have hu : Rate u :=
    hp.comp ((((Rate.const 2).mul Rate.base).add (Rate.const 1)).add hpc)
  let K := 1 + code.length + (instr dup [] ic).length + ic.length +
    (instr swap [] tc).length + tc.length + body.length + k.length +
    (instr loop body k).length + (instr ret [] []).length
  have hover := (((((Rate.const K).add Rate.base).add hpi).add hpt).add hpc).add hu
  refine ⟨code,_, (hpt.mul (hu.add (Rate.const 2))).add ((Rate.const 16).mul hover), ?_⟩
  intro n x s hx
  have h₁ := Runs.one (vmStep_dup (instr dup [] ic) (enc x) s)
  have h₂ := Runs.one (vmStep_dup ic (enc x) (joinB (enc x) s))
  have h₃ := hic n x (joinB (enc x) (joinB (enc x) s)) hx
  have h₄ := Runs.one (vmStep_swap tc (init x) (enc x) (joinB (enc x) s))
  have h₅ := htc n x (joinB (init x) (joinB (enc x) s)) hx
  have hinit : (init x).length ≤ pi n := out_le h₃
  have hticks : (ticks x).length ≤ pt n := out_le h₅
  have hcap : (cap x).length ≤ pc n := out_le (hcc n x [] hx)
  let acc := fun i => iterateBits step x (init x) i
  have hbound (i : Nat) (le : i ≤ (ticks x).length) : (acc i).length ≤ pc n :=
    Nat.le_trans (hb x i le) hcap
  have hh (i : Nat) (hh' : i < (ticks x).length) (r : Bits) :
      Runs (state body (joinB (enc x) (acc i)) r)
        (state (instr ret [] []) (acc (i+1)) r) (u n) (u n + r.length) := by
    have ha := hbound i (by omega)
    apply hbody (2*n + 1 + pc n) (x, acc i) r
    simp only [enc_pair, enc_bits, joinB_length]
    omega
  have h₆ := loop_run body k (enc x) s acc (ticks x).length (pc n) (u n)
    hbound hh (ticks x) 0 (Nat.zero_add _)
  have hprod := Nat.mul_le_mul_right (u n + 2) hticks
  apply (((((h₁.concat h₂).concat h₃).concat h₄).concat h₅).concat h₆).widen
  · simp only [K]
    omega
  · simp only [Nat.max_le, state_length, enc_bits, joinB_length, K, code]
    omega

end OWF.VM
