import OWF.DecisionProgram

namespace OWF.DecisionGame

open BitGame

/-- The classifier uses a uniformly random threshold to sample a bit.
    N is the outer length. The first field gives the inner threshold width. -/
def predictor (A : Test) (N : Nat) : Test := fun p =>
  fraction (fun y r => A (unary N,y,r)) p.1.length p.2.1 p.2.2

/-- An arbitrary family of classifiers indexed by a unary choice. -/
abbrev Family := Bits × Bits × Bits × Bits → Bool

def atIndex (A : Family) (i : Bits) : Test := fun p => A (i,p)

private abbrev Input := (Bits × Bits × Bits) × Bits
private abbrev Reg := Input × Bits × Bits

private def stride (l N : Nat) := Amp.base 0 N + coins l N

private def sampleBit (A : Family) (l : Nat) (z : Reg) :=
  let N := z.1.2.length
  nextBit (predictor (atIndex A (fstB z.1.1.2.2)) N) (Amp.base 0 N) (joinB z.1.1.2.1 z.2.2)
    (Amp.block (stride l N) z.2.1.length (sndB z.1.1.2.2))

private def step (A : Family) (l : Nat) (z : Reg) :=
  z.2.2 ++ [sampleBit A l z]

private theorem poly_step {A : Family} (ha : Poly A) (l : Nat) : Poly (step A l) := by
  have hN : Poly (fun z : Reg => z.1.2) := Poly.snd.comp Poly.fst
  have hy : Poly (fun z : Reg => z.1.1.2.1) :=
    Poly.fst.comp (Poly.snd.comp (Poly.fst.comp Poly.fst))
  have hr : Poly (fun z : Reg => z.1.1.2.2) :=
    Poly.snd.comp (Poly.snd.comp (Poly.fst.comp Poly.fst))
  have hp : Poly (fun z : Reg => z.2.2) := Poly.snd.comp Poly.snd
  have hi : UPoly (fun z : Reg => z.2.1.length) := UPoly.len (Poly.fst.comp Poly.snd)
  have hn := (Amp.poly_base 0).comp hN
  have ht := Amp.poly_block (hn.add ((Univ.poly_coins l).comp hN)) hi (poly_sndB.comp hr)
  have hj := hy.joinB hp
  have hc := (codeAt_poly.comp (poly_sndB.comp hj)).joinB hj
  have hb : Poly (sampleBit A l) :=
    by
      have hpair := Poly.pair hn ht
      have hpos := hc.joinB (Poly.take.comp hpair)
      have hpred := ha.comp ((poly_fstB.comp hr).pair
        ((Poly.size.comp hN).pair (hpos.pair (Poly.drop.comp hpair))))
      unfold sampleBit
      simpa only [nextBit,predictor,atIndex,fraction,unary_length,stride] using hpred
  have he (b : Bool) : (if b then [true] else [false]) = [b] := by cases b <;> rfl
  simpa only [step, he] using Poly.append.comp
    (hp.pair (Poly.branch hb (Poly.const [true]) (Poly.const [false])))

private theorem steps (A : Family) (l : Nat) (p : Input) (t : Nat) :
    indexed (step A l) p [] t =
      chain (nextBit (predictor (atIndex A (fstB p.1.2.2)) p.2.length) (Amp.base 0 p.2.length))
        (stride l p.2.length) p.1.2.1 [] (sndB p.1.2.2) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [indexed, ih, chain_split _ _ _ _ _ t 1]
    simp only [step, sampleBit, unary_length, Amp.block, chain]

private theorem poly_chain {A : Family} (ha : Poly A) (l : Nat) :
    Poly (fun p : Input =>
      chain (nextBit (predictor (atIndex A (fstB p.1.2.2)) p.2.length) (Amp.base 0 p.2.length))
        (stride l p.2.length) p.1.2.1 [] (sndB p.1.2.2) p.1.1.length) := by
  have ht : UPoly (fun p : Input => p.1.1.length) := UPoly.len (Poly.fst.comp Poly.fst)
  have hl (p : Input) (i : Nat) : (indexed (step A l) p [] i).length = i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [indexed, step, List.length_append, ih,
        List.length_cons, List.length_nil]
  have h := poly_indexed ht (Poly.const []) ht (poly_step ha l)
    (fun p i hi => by rw [hl]; exact hi)
  simpa only [steps] using h

private theorem extend (f : Bits → Bits) (C : Attack) (k n m : Nat)
    (p : Bits → Bits → Bool) (hm : m ≤ coins k n)
    (h : ∀ x r s : Bits, r.length = m → p x r = true →
      wins f C n (r ++ s) (f x) = true) :
    W n (fun x => W m (fun r => if p x r then 1 else 0)) * 2^(coins k n) ≤
      successes f C k n * 2^m := by
  let d := coins k n - m
  have hd : coins k n = m+d := (Nat.add_sub_of_le hm).symm
  have hc : successes f C k n =
      W n (fun x => W (coins k n) (fun r => if wins f C n r (f x) then 1 else 0)) := by
    rw [W_swap]
    simp only [W,sum_map_indicator,successes,OWF.hits]
    rfl
  rw [hd,Nat.pow_add,Nat.mul_comm (2^m),← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [hc,hd,Nat.mul_comm,← W_const,W_swap]
  apply W_mono
  intro x _
  rw [W_swap,W_split]
  apply W_mono
  intro r hr
  apply W_mono
  intro s _
  cases hp : p x r with
  | false => simp
  | true => simp [h x r s hr hp]

/-- One attack covers all outer lengths in a quartic window and all
    indices up to a polynomial in the outer length.
    Recover the middle length by taking the integer square root of the
    candidate outer length. Each round uses n threshold bits followed by
    the classifier's own fresh coins. -/
theorem menu_search {f : Bits → Bits} (hf : Poly f) {A : Family} (ha : Poly A) (l d : Nat) :
    ∃ C : Attack, Poly C ∧ ∃ k : Nat, ∀ m n N i : Nat, m^2 ≤ n → n < (m+1)^2 →
      n^2 ≤ N → N < (n+1)^2 → i ≤ (N+2)^d →
      let b := n + coins l N
      W m (fun x => W (b*m) (fun r =>
        if IL.verifies f m (f x) (BitGame.chain (BitGame.nextBit (predictor (atIndex A (unary i)) N) n)
          b (f x) [] r m) then 1 else 0)) * 2^(coins k m) ≤
        successes f C k m * 2^(b*m) := by
  obtain ⟨C,hC,hsearch⟩ := Univ.search (M := fun m => (m+1)^4) hf (poly_chain ha l)
    (((UPoly.len Poly.ident).add (UPoly.const 1)).pow 4)
  let trial : Univ.Trial := fun p => C (p.1.1,p.1.2.1,joinB p.2 p.1.2.2)
  have ht : Poly trial := hC.comp ((Poly.fst.comp Poly.fst).pair
    ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair
      (Poly.snd.joinB (Poly.snd.comp (Poly.snd.comp Poly.fst)))))
  obtain ⟨D,hD,hmenu⟩ := Univ.search (M := fun m => ((m+1)^4+2)^d) hf ht
    (((((UPoly.len Poly.ident).add (UPoly.const 1)).pow 4).add (UPoly.const 2)).pow d)
  obtain ⟨j,hj⟩ := Univ.tape_room 4 l
  refine ⟨D,hD,j+1,fun m n N i _ hn hN hhi hi => ?_⟩
  have hmax : N ≤ (m+1)^4 := by
    rw [show 4 = 2*2 by decide, Nat.pow_mul]
    exact Nat.le_trans (Nat.le_of_lt hhi) (Nat.pow_le_pow_left hn 2)
  have hle : n ≤ N := Nat.le_trans (Nat.le_pow (by decide : 0 < 2)) hN
  let b := n + coins l N
  have hlen : b*m ≤ coins (j+1) m := by
    have he := hj m N (Nat.le_trans hmax (Nat.pow_le_pow_left (by omega) 4))
    have hb : b ≤ coins j m := Nat.le_trans (Nat.add_le_add_right hle _) he
    unfold coins at hb ⊢
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul hb (by omega)
  let B := nextBit (predictor (atIndex A (unary i)) N) n
  apply extend f D _ m (b*m) (fun x r => IL.verifies f m (f x) (chain B b (f x) [] r m)) hlen
  intro x r s hr hw
  have hi' : i ≤ ((m+1)^4+2)^d := Nat.le_trans hi (Nat.pow_le_pow_left (by omega) _)
  have hs := hsearch m N (f x) (joinB (unary i) (r++s)) hmax
  simp only [unary_length, stride, fstB_joinB, sndB_joinB, Amp.base_eq 0 n N hN hhi] at hs
  have ht : chain B b (f x) [] (r++s) m = chain B b (f x) [] r m := by
    rw [← chain_take B b (f x) [] (r++s) m]
    have he : (r++s).take (b*m) = r := by rw [← hr,List.take_left]
    rw [he]
  have hv := of_decide_eq_true hw
  rw [← ht] at hv
  have hw' := of_decide_eq_true (hs hv.1 hv.2)
  exact hmenu m i (f x) (r++s) hi' hw'.1 hw'.2

/-- The fixed classifier case uses just the initial index. -/
theorem nested_search {f : Bits → Bits} (hf : Poly f) {A : Test} (ha : Poly A) (l : Nat) :
    ∃ C : Attack, Poly C ∧ ∃ k : Nat, ∀ m n N : Nat, m^2 ≤ n → n < (m+1)^2 →
      n^2 ≤ N → N < (n+1)^2 →
      let b := n + coins l N
      W m (fun x => W (b*m) (fun r =>
        if IL.verifies f m (f x) (BitGame.chain (BitGame.nextBit (predictor A N) n)
          b (f x) [] r m) then 1 else 0)) * 2^(coins k m) ≤
        successes f C k m * 2^(b*m) := by
  obtain ⟨C,hc,k,h⟩ := menu_search hf (ha.comp (Poly.snd (X := Bits))) l 0
  exact ⟨C,hc,k,fun m n N lo hi lo' hi' =>
    h m n N 0 lo hi lo' hi' (Nat.zero_le _)⟩

end OWF.DecisionGame
