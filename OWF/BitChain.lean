import OWF.BitGame
import OWF.BitPoly

namespace OWF.BitGame

/-- Only the first b*t tape bits are used in t rounds. -/
theorem chain_take (B : Bits → Bits → Bool) (b : Nat) (y p r : Bits) (t : Nat) :
    chain B b y p (r.take (b*t)) t = chain B b y p r t := by
  induction t generalizing p r with
  | zero => rfl
  | succ t ih =>
    rw [chain, chain, List.take_take, List.drop_take, Nat.mul_succ,
      Nat.min_eq_left (by omega), Nat.add_sub_cancel]
    exact ih _ _

/-- Running s rounds followed by t rounds is the same as running s+t
    rounds. The second part consumes the unexamined suffix of the tape. -/
theorem chain_split (B : Bits → Bits → Bool) (b : Nat) (y p r : Bits) (s t : Nat) :
    chain B b y p r (s+t) =
      chain B b y (chain B b y p r s) (r.drop (b*s)) t := by
  induction s generalizing p r with
  | zero => simp [chain]
  | succ s ih =>
    rw [Nat.succ_add, chain, chain, ih, List.drop_drop,
      Nat.mul_succ, Nat.add_comm b]

private abbrev Input := (Bits × Bits × Bits) × Bits
private abbrev Reg := Input × Bits × Bits

/-- Step number i uses the i-th b-bit block to append one bit to the
    running prefix. -/
private def roundBit (A : Test) (l : Nat) (z : Reg) : Bool :=
  nextBit A z.1.2.length (joinB z.1.1.2.1 z.2.2)
    (Amp.block (coins l z.1.2.length) z.2.1.length z.1.1.2.2)

private def roundStep (A : Test) (l : Nat) (z : Reg) : Bits :=
  z.2.2 ++ [roundBit A l z]

private theorem roundStep_poly {A : Test} (ha : Poly A) (l : Nat) :
    Poly (roundStep A l) := by
  have hn : Poly (fun z : Reg => z.1.2) := Poly.snd.comp Poly.fst
  have hy : Poly (fun z : Reg => z.1.1.2.1) :=
    Poly.fst.comp (Poly.snd.comp (Poly.fst.comp Poly.fst))
  have hr : Poly (fun z : Reg => z.1.1.2.2) :=
    Poly.snd.comp (Poly.snd.comp (Poly.fst.comp Poly.fst))
  have hp : Poly (fun z : Reg => z.2.2) := Poly.snd.comp Poly.snd
  have hi : UPoly (fun z : Reg => z.2.1.length) := UPoly.len (Poly.fst.comp Poly.snd)
  have ht := Amp.poly_block ((Univ.poly_coins l).comp hn) hi hr
  have hb : Poly (roundBit A l) :=
    (poly_nextBit ha).comp (hn.pair ((hy.joinB hp).pair ht))
  have he (b : Bool) : (if b then [true] else [false]) = [b] := by cases b <;> rfl
  simpa only [roundStep, he] using Poly.append.comp
    (hp.pair (Poly.branch hb (Poly.const [true]) (Poly.const [false])))

private theorem round_eq (A : Test) (l : Nat) (p : Input) (t : Nat) :
    indexed (roundStep A l) p [] t =
      chain (nextBit A p.2.length) (coins l p.2.length) p.1.2.1 [] p.1.2.2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [indexed, ih, chain_split _ _ _ _ _ t 1]
    simp only [roundStep, roundBit, unary_length, Amp.block, chain]

private theorem round_length (A : Test) (l : Nat) (p : Input) (i : Nat) :
    (indexed (roundStep A l) p [] i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [indexed, roundStep, List.length_append, ih,
      List.length_cons, List.length_nil]

/-- The first input supplies the number of rounds, the last input
    the public security parameter sent to the bit simulator. -/
theorem poly_run {A : Test} (ha : Poly A) (l : Nat) :
    Poly (fun p : (Bits × Bits × Bits) × Bits =>
      chain (nextBit A p.2.length) (coins l p.2.length) p.1.2.1 [] p.1.2.2 p.1.1.length) := by
  have ht : UPoly (fun p : Input => p.1.1.length) := UPoly.len (Poly.fst.comp Poly.fst)
  have h := poly_indexed ht (Poly.const []) ht (roundStep_poly ha l)
    (fun p i hi => by rw [round_length]; exact hi)
  simpa only [round_eq] using h

end OWF.BitGame
