import OWF.UTrace
import OWF.UEnum

namespace OWF.VM

private abbrev Input := Bits × Bits × Bits

private def start (p : Input) :=
  (state (codeAt p.2.1.length) p.2.2 []).take p.1.length

private def boundedStep (q : Input × Bits) :=
  (vmStep q.2).take q.1.1.length

/-- The first string pays for both the number of steps and maximal state size.
    Invalid code, truncated configurations and unfinished runs still give a
    total evaluator with bounded output. -/
def eval (p : Bits × Bits × Bits) : Bits :=
  let final := iterateBits boundedStep p (start p) p.1.length
  (fstB (sndB final)).take p.1.length

theorem eval_length (p : Bits × Bits × Bits) : (eval p).length ≤ p.1.length := by
  simp [eval, List.length_take, Nat.min_le_left]

theorem poly_eval : Poly eval := by
  have hi : Poly start := Poly.take.comp (Poly.fst.pair
    ((codeAt_poly.comp (Poly.fst.comp Poly.snd)).joinB
      ((Poly.snd.comp Poly.snd).joinB (Poly.const []))))
  have hs : Poly boundedStep :=
    Poly.take.comp ((Poly.fst.comp Poly.fst).pair (poly_vmStep.comp Poly.snd))
  have hb (p : Input) (i : Nat) (_ : i ≤ p.1.length) :
      (iterateBits boundedStep p (start p) i).length ≤ p.1.length := by
    cases i <;> simp [iterateBits, start, boundedStep, List.length_take, Nat.min_le_left]
  have hr := Poly.loop Poly.fst hi Poly.fst hs hb
  exact Poly.take.comp (Poly.fst.pair (poly_fstB.comp (poly_sndB.comp hr)))

private theorem next_first (p : Input) (s : Bits) (t : Nat) :
    iterateBits boundedStep p s (t+1) =
    iterateBits boundedStep p (boundedStep (p,s)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterateBits, ih, iterateBits]

private theorem simulate (p : Input) {s z : Bits} {t L : Nat}
    (h : Runs s z t L) (hl : L = p.1.length) (hz : vmStep z = z) :
    iterateBits boundedStep p (s.take p.1.length) t = z := by
  induction h with
  | stop hx =>
    subst hl
    rw [List.take_of_length_le hx]
    rename_i x k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterateBits, ih, boundedStep, hz, List.take_of_length_le hx]
  | next he hx _ ih =>
    subst hl
    rw [List.take_of_length_le hx, next_first, boundedStep, he]
    exact ih rfl hz

theorem eval_complete {f : Bits → Bits} (h : Compiles f) :
    ∃ i e : Nat, ∀ (x : Bits) (n : Nat),
      (x.length+2)^e ≤ n → eval (unary n, unary i, x) = f x := by
  obtain ⟨c,r,⟨e,he⟩,hr⟩ := h []
  obtain ⟨i,rfl⟩ := codeAt_surj c
  refine ⟨i,e,fun x n hn => ?_⟩
  have hrun := hr x.length x [] (by simp)
  have hb := Nat.le_trans (he x.length) hn
  have hout := Nat.le_trans (out_le hrun) hb
  have hw : Runs (state (codeAt i) x []) (state [] (f x) []) n (unary n).length :=
    hrun.widen hb (by simpa using hb)
  have hs := simulate (unary n, unary i, x) hw rfl (vmStep_empty _ _)
  simp only [unary_length] at hs
  simp only [eval, start, unary_length]
  rw [hs]
  simp only [state, sndB_joinB, fstB_joinB]
  exact List.take_of_length_le hout

private theorem truncated_datum (d : Nat) (x : Bits) (hx : d ≤ x.length) :
    (joinB x []).take d = unary d := by
  rw [joinB, List.append_assoc, List.append_assoc,
    List.take_append_of_le_length (by simpa using hx)]
  simp only [unary, List.take_replicate, Nat.min_eq_left hx]

/-- When the input has at least b bits, the initial state bound b cuts
    off the data before any of its bits reach the interpreter. -/
theorem eval_blind (b i : Nat) (x z : Bits) (hx : b ≤ x.length) (hz : b ≤ z.length) :
    eval (unary b,unary i,x) = eval (unary b,unary i,z) := by
  have h0 : start (unary b,unary i,x) = start (unary b,unary i,z) := by
    simp only [start, unary_length, state]
    rw [joinB, List.take_append_eq_append_take,
      truncated_datum _ x (by omega), joinB,
      List.take_append_eq_append_take (l₂ := joinB z []),
      truncated_datum _ z (by omega)]
  have he (t : Nat) :
      iterateBits boundedStep (unary b,unary i,x) (start (unary b,unary i,x)) t =
      iterateBits boundedStep (unary b,unary i,z) (start (unary b,unary i,z)) t := by
    induction t with
    | zero => exact h0
    | succ t ih => rw [iterateBits, iterateBits, ih]; rfl
  simp only [eval, he]

end OWF.VM
