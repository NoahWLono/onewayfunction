import OWF.RelModel

namespace OWF.Rel

private def step (P : Code) (F : Oracle.Table) (p : Bits × Bits) : Bits :=
  move P p.1 p.2 (F (ask P p.1 p.2))

private theorem shift (P : Code) (F : Oracle.Table) (x s : Bits) (t : Nat) :
    iterateBits (step P F) x s (t+1) =
      iterateBits (step P F) x (step P F (x,s)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterateBits, ih, iterateBits]

private theorem loop_eq (P : Code) (F : Oracle.Table) (x s : Bits) (t : Nat) :
    loop P F x s t = iterateBits (step P F) x s t := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [loop, ih, shift]; rfl

private theorem poly_step {P : Code} (hp : Good P) {F : Oracle.Table} (hF : Poly F) :
    Poly (step P F) := by
  have hc := (Univ.poly_coins P.clock).comp (Poly.fst (X := Bits) (Y := Bits))
  have ha : Poly (fun p : Bits × Bits => ask P p.1 p.2) := by
    simpa only [unary_length] using Poly.take.comp (Poly.pair hc
      (hp.1.comp (Poly.fst.pair (Poly.snd.pair (Poly.const [])))))
  simpa only [unary_length] using Poly.take.comp (Poly.pair hc
    (hp.2.comp (Poly.fst.pair (Poly.snd.pair (hF.comp ha)))))

/-- Inline a polynomial oracle into each iteration. The clock is also
    an output cap on every state update, even for a long reply. -/
theorem efficient_poly {F : Oracle.Table} (hF : Poly F) {f : Bits → Bits}
    (hf : Efficient F f) : Poly f := by
  obtain ⟨P,hp,rfl⟩ := hf
  have hc := Univ.poly_coins P.clock
  have hb (x : Bits) (t : Nat) (_ : t ≤ (unary (coins P.clock x.length)).length) :
      (iterateBits (step P F) x [] t).length ≤ (unary (coins P.clock x.length)).length := by
    cases t with
    | zero => exact Nat.zero_le _
    | succ t => simp [iterateBits,step,move,Nat.min_le_left]
  unfold eval
  simpa only [eval,loop_eq,unary_length] using
    Poly.loop hc (Poly.const []) hc (poly_step hp hF) hb

end OWF.Rel
