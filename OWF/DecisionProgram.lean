import OWF.DecisionGame

namespace OWF.DecisionGame

/-- Use the first n tape bits for the threshold, and pass the rest to A. -/
theorem poly_fraction {A : Test} (ha : Poly A) :
    Poly (fun p : (Bits × Bits × Bits) × Bits =>
      fraction (fun y r => A (p.2,y,r)) p.1.1.length p.1.2.1 p.1.2.2) := by
  have parts : Poly (fun p : (Bits × Bits × Bits) × Bits => (p.1.1,p.1.2.2)) :=
    (Poly.fst.comp Poly.fst).pair (Poly.snd.comp (Poly.snd.comp Poly.fst))
  have hy : Poly (fun p : (Bits × Bits × Bits) × Bits => p.1.2.1) :=
    Poly.fst.comp (Poly.snd.comp Poly.fst)
  exact ha.comp (Poly.snd.pair ((hy.joinB (Poly.take.comp parts)).pair (Poly.drop.comp parts)))

private abbrev Input := Bits × Bits × Bits
private abbrev Reg := Input × Bits × Bits

private def voteStep (A : Test) (k : Nat) (z : Reg) : Bits :=
  if A (z.1.1, z.1.2.1, IL.block (coins k z.1.1.length) z.2.1.length z.1.2.2)
  then z.2.2 ++ [true] else z.2.2

private theorem voteStep_poly {A : Test} (ha : Poly A) (k : Nat) :
    Poly (voteStep A k) := by
  have hn : Poly (fun z : Reg => z.1.1) := Poly.fst.comp Poly.fst
  have hy : Poly (fun z : Reg => z.1.2.1) := Poly.fst.comp (Poly.snd.comp Poly.fst)
  have hr : Poly (fun z : Reg => z.1.2.2) := Poly.snd.comp (Poly.snd.comp Poly.fst)
  have hi : UPoly (fun z : Reg => z.2.1.length) := UPoly.len (Poly.fst.comp Poly.snd)
  have hp : Poly (fun z : Reg => z.2.2) := Poly.snd.comp Poly.snd
  have h := ha.comp (hn.pair (hy.pair (Amp.poly_block ((Univ.poly_coins k).comp hn) hi hr)))
  exact Poly.branch h (Poly.append.comp (hp.pair (Poly.const [true]))) hp

private theorem voteStep_eq (A : Test) (k : Nat) (p : Input) (t : Nat) :
    indexed (voteStep A k) p [] t =
      unary (votes (fun s => A (p.1,p.2.1,s)) (coins k p.1.length) p.2.2 t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [indexed, voteStep, ih, votes]
    simp only [unary_length]
    split <;> simp [unary, List.replicate_succ']

private theorem votes_le (A : Bits → Bool) (b : Nat) (r : Bits) (t : Nat) :
    votes A b r t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [votes]; split <;> omega

private theorem votes_poly {A : Test} (ha : Poly A) (k e : Nat) :
    UPoly (fun p : Input =>
      votes (fun s => A (p.1,p.2.1,s)) (coins k p.1.length) p.2.2 ((p.1.length+2)^e)) := by
  have ht : UPoly (fun p : Input => (p.1.length+2)^e) :=
    (Univ.poly_coins e).comp Poly.fst
  have h := poly_indexed ht (Poly.const []) ht (voteStep_poly ha k) (by
    intro p i hi
    rw [voteStep_eq,unary_length]
    exact Nat.le_trans (votes_le _ _ _ _) hi)
  simpa only [UPoly, voteStep_eq] using h

/-- Count votes in unary on consecutive disjoint blocks. Ties select true,
    exactly as in the definition of majority. -/
theorem poly_majority {A : Test} (ha : Poly A) (k e : Nat) :
    ∃ B : Test, Poly B ∧ ∃ l : Nat, ∀ n,
      coins k n * (n+2)^e ≤ coins l n ∧ ∀ y r : Bits,
      B (unary n,y,r) =
        majority (fun s => A (unary n,y,s)) (coins k n) ((n+2)^e)
          (r.take (coins k n * (n+2)^e)) := by
  have ht : UPoly (fun p : Input => (p.1.length+2)^e) :=
    (Univ.poly_coins e).comp Poly.fst
  have hm := ht.le ((UPoly.const 2).mul (votes_poly ha k e))
  have hlen : UPoly (fun p : Input => coins k p.1.length * (p.1.length+2)^e) :=
    ((Univ.poly_coins k).comp Poly.fst).mul ht
  have hr : Poly (fun p : Input => p.2.2.take (coins k p.1.length * (p.1.length+2)^e)) := by
    simpa only [unary_length] using
      Poly.take.comp (Poly.pair hlen (Poly.snd.comp Poly.snd))
  have hb := hm.comp (Poly.fst.pair ((Poly.fst.comp Poly.snd).pair hr))
  refine ⟨_,hb,k+e,fun n => ⟨?_,fun y r => ?_⟩⟩
  · simp [coins,Nat.pow_add]
  · simp only [unary_length, majority]

end OWF.DecisionGame
