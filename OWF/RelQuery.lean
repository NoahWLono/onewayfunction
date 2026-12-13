import OWF.RelModel

namespace OWF.Rel

/-- A computation depending on one oracle answer fits the fixed-round
model. Extra rounds repeat the same query and overwrite the state with
the same answer-dependent result. -/
theorem query_once (F : Oracle.Table) {q : Bits → Bits} {p : Bits × Bits → Bits}
    (hq : Poly q) (hp : Poly p)
    (hl : ∃ k, ∀ x : Bits, (p (x,F (q x))).length ≤ coins k x.length) :
    Efficient F (fun x => p (x,F (q x))) := by
  obtain ⟨i,hi⟩ := hq.length_bound
  obtain ⟨k,hk⟩ := hl
  let P : Code := ⟨max i k,fun a => q a.1,fun a => p (a.1,a.2.2)⟩
  refine ⟨P,⟨hq.comp Poly.fst,hp.comp (Poly.fst.pair (Poly.snd.comp Poly.snd))⟩,?_⟩
  funext x
  have hquery (s : Bits) : ask P x s = q x :=
    List.take_of_length_le (Nat.le_trans (hi x)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_left i k)))
  have hmove (s : Bits) : move P x s (F (ask P x s)) = p (x,F (q x)) := by
    rw [hquery]
    exact List.take_of_length_le (Nat.le_trans (hk x)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right i k)))
  have hloop (t : Nat) (s : Bits) : loop P F x s (t+1) = p (x,F (q x)) := by
    induction t generalizing s with
    | zero => rw [loop,loop,hmove]
    | succ t ih => rw [loop,ih]
  have hpos : 0 < coins P.clock x.length := Nat.pow_pos (by omega)
  unfold eval
  rw [show coins P.clock x.length = coins P.clock x.length - 1 + 1 by omega]
  exact hloop _ _

/-- Ordinary polynomial computations may ignore the oracle response. -/
theorem include_poly (F : Oracle.Table) {f : Bits → Bits} (hf : Poly f) : Efficient F f :=
  query_once F (q := fun x => x) (p := fun x => f x.1)
    Poly.ident (hf.comp Poly.fst) hf.length_bound

/-- A length-doubling oracle is itself an efficient relative function. -/
theorem self {F : Oracle.Table} (hf : Doubles F) : Efficient F F := by
  apply query_once F (q := fun x => x) (p := fun x => x.2) Poly.ident Poly.snd
  refine ⟨2,fun x => ?_⟩
  change (F x).length ≤ (x.length+2)^2
  rw [hf,Nat.pow_two]
  have := Nat.mul_le_mul_left (x.length+2) (show 2 ≤ x.length+2 by omega)
  omega

end OWF.Rel
