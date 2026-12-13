import OWF.Amplify
import OWF.PrefixTape

/-! Eliminate quantification over the program algebra in favor of a concrete
integer sequence. Evaluation is finite, although the naive running times
are extremely large. No asymptotic separation is assumed. -/

namespace OWF.Univ

def request (u y r : Bits) := joinB u (joinB y r)

def decodeAttack (A : Attack) (x : Bits) :=
  A (fstB x, fstB (sndB x), sndB (sndB x))

@[simp] theorem decode_request (A : Attack) (u y r : Bits) :
    decodeAttack A (request u y r) = A (u,y,r) := by simp [decodeAttack, request]

theorem poly_decode {A : Attack} (ha : Poly A) : Poly (decodeAttack A) :=
  ha.comp (poly_fstB.pair ((poly_fstB.comp poly_sndB).pair (poly_sndB.comp poly_sndB)))

theorem poly_coins (c : Nat) : UPoly (fun x : Bits => coins c x.length) :=
  ((UPoly.len Poly.ident).add (UPoly.const 2)).pow c

/-- Run one program on the encoded request with the specified budget. -/
def simulate (c : Nat) : Trial := fun p =>
  VM.eval (unary (coins c p.1.1.length),p.2,request p.1.1 p.1.2.1 p.1.2.2)

theorem poly_simulate (c : Nat) : Poly (simulate c) := by
  have h : Poly (fun p : (Bits × Bits × Bits) × Bits => p.1.1) :=
    Poly.fst.comp Poly.fst
  exact VM.poly_eval.comp (Poly.pair ((poly_coins c).comp h)
    (Poly.snd.pair (h.joinB ((Poly.fst.comp (Poly.snd.comp Poly.fst)).joinB
      (Poly.snd.comp (Poly.snd.comp Poly.fst))))))

def programs (c : Nat) := scan universal (simulate c) id

theorem poly_programs (c : Nat) : Poly (programs c) :=
  poly_scan universal_poly (poly_simulate c) (UPoly.len Poly.ident)

/-- Feed one prefix of the long tape to each of the first n+1 programs. -/
def withPrefix (c : Nat) : Trial := fun p =>
  programs c (p.1.1, p.1.2.1, p.1.2.2.take p.2.length)

def solver (c : Nat) := scan universal (withPrefix c) (coins c)

theorem poly_solver (c : Nat) : Poly (solver c) := by
  apply poly_scan universal_poly _ (poly_coins c)
  exact (poly_programs c).comp ((Poly.fst.comp Poly.fst).pair
    ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair
      (Poly.take.comp (Poly.snd.pair (Poly.snd.comp (Poly.snd.comp Poly.fst))))))

theorem solver_finds (n i c : Nat) (y r s : Bits) (hi : i ≤ n)
    (hr : r.length ≤ coins c n)
    (h : let z := VM.eval (unary (coins c n),unary i,request (unary n) y r)
         z.length = n ∧ universal z = y) :
    wins universal (solver c) n (r ++ s) y = true := by
  have hp := scan_correct universal (simulate c) id n i y r hi
  simp only [simulate, unary_length] at hp
  have he := of_decide_eq_true (hp h.1 h.2)
  have ho := scan_correct universal (withPrefix c) (coins c) n r.length y (r++s) hr
  simp only [withPrefix, unary_length, List.take_left] at ho
  exact ho he.1 he.2

theorem request_bound (k : Nat) :
    ∃ d, ∀ x r : Bits, r.length = coins k x.length →
      (request (unary x.length) (universal x) r).length + 2 ≤ (x.length+2)^d := by
  have hp := Poly.size.joinB (universal_poly.joinB (poly_coins k))
  obtain ⟨d,hd⟩ := hp.growth
  refine ⟨d, fun x r hr => ?_⟩
  simpa only [request,weight_bits,joinB_length,unary_length,hr] using hd x

/-- For each polynomial attack, one fixed clock suffices on every
    sufficiently large input and every extension of its tape. -/
theorem dominates {A : Attack} (ha : Poly A) (k : Nat) :
    ∃ c, k ≤ c ∧ ∃ N, ∀ n, N ≤ n → ∀ x r s : Bits, x.length = n →
      r.length = coins k n → wins universal A n r (universal x) = true →
      wins universal (solver c) n (r++s) (universal x) = true := by
  obtain ⟨i,e,he⟩ := VM.eval_complete (VM.compile (poly_decode ha))
  obtain ⟨d,hd⟩ := request_bound k
  let c := max k (d*e)
  refine ⟨c,by unfold c; omega,i,fun n hn x r s hx hr hw => ?_⟩
  have hl := hd x r (by rwa [hx])
  rw [hx] at hl
  have fit : ((request (unary n) (universal x) r).length + 2)^e ≤ coins c n := by
    apply Nat.le_trans (Nat.pow_le_pow_left hl _)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  apply solver_finds n i c _ _ _ hn
  · rw [hr]; exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  · rw [he _ _ fit,decode_request]
    exact of_decide_eq_true hw

def passes (c n : Nat) : Prop :=
  2 * successes universal (solver c) c n ≤ trials c n

theorem fixed_clocks :
    (∀ c : Nat, ∃ N, ∀ n : Nat, N ≤ n → passes c n) ↔ ExistsOWF := by
  rw [← Amp.universal_half_iff]
  constructor
  · intro h A ha k
    obtain ⟨c,hc,N,hN⟩ := dominates ha k
    obtain ⟨M,hM⟩ := h c
    exact ⟨max M N,fun n hn =>
      half_transfer universal A _ k c n hc
        (fun x r s hx hr _ => hN n (by omega) x r s hx hr) (hM n (by omega))⟩
  · exact fun h c => h (solver c) (poly_solver c) c

/-- First exponent up to n at which the verified search wins more than
    half of all trials. The sentinel n+1 means no such exponent was found. -/
def threshold (n : Nat) : Nat :=
  ((List.range (n+1)).find? (fun c =>
    decide (trials c n < 2 * successes universal (solver c) c n))).getD (n+1)

theorem threshold_gt {b n : Nat} (hb : b ≤ n) :
    b < threshold n ↔ ∀ c, c ≤ b → passes c n := by
  let p := fun c => decide (trials c n < 2 * successes universal (solver c) c n)
  have h (c : Nat) : passes c n ↔ ¬ p c = true := by simp [passes,p]
  change b < ((List.range (n+1)).find? p).getD (n+1) ↔ _
  cases he : (List.range (n+1)).find? p with
  | none =>
    constructor
    · exact fun _ c hc => (h c).mpr (List.find?_eq_none.mp he c (List.mem_range.mpr (by omega)))
    · exact fun _ => Nat.lt_succ_of_le hb
  | some j =>
    change b < j ↔ _
    constructor
    · intro hj c hc
      apply (h c).mpr
      obtain ⟨_,xs,ys,heq,hh⟩ := List.find?_eq_some_iff_append.mp he
      have hp : (List.range (n+1))[xs.length]? = some j := by
        rw [heq]; simp
      have hx : xs.length = j := by
        have lt : xs.length < n+1 := by
          have := congrArg List.length heq
          simp at this
          omega
        rw [List.getElem?_eq_getElem (by simpa using lt), List.getElem_range] at hp
        exact Option.some.inj hp
      have hmem : c ∈ xs := by
        have ht : c < xs.length := by omega
        have hh' : (List.range (n+1))[c]? = some c := by
          rw [List.getElem?_eq_getElem (by simp; omega),List.getElem_range]
        rw [heq,List.getElem?_append_left ht] at hh'
        exact List.mem_of_getElem? hh'
      simpa using hh c hmem
    · intro hall
      exact Nat.lt_of_not_ge (fun hle => (h j).mp (hall j hle) (List.find?_some he))

/-- An entirely arithmetic statement about a specific computable sequence.
    Its divergence is open. -/
theorem divergence_iff :
    (∀ b : Nat, ∃ N, ∀ n : Nat, N ≤ n → b < threshold n) ↔ ExistsOWF := by
  rw [← fixed_clocks]
  constructor
  · intro h c
    obtain ⟨N,hN⟩ := h c
    exact ⟨max N c,fun n hn =>
      (threshold_gt (b := c) (by omega : c ≤ n)).mp (hN n (by omega)) c (Nat.le_refl _)⟩
  · intro h b
    have both (j : Nat) : ∃ M, ∀ n : Nat, M ≤ n → ∀ c, c ≤ j → passes c n := by
      induction j with
      | zero =>
        obtain ⟨M,hM⟩ := h 0
        exact ⟨M, fun n hn c hc => by rw [show c = 0 by omega]; exact hM n hn⟩
      | succ j ih =>
        obtain ⟨M,hM⟩ := ih
        obtain ⟨K,hK⟩ := h (j+1)
        refine ⟨max M K,fun n hn c hc => ?_⟩
        rcases Nat.eq_or_lt_of_le hc with h'|h'
        · rw [h']; exact hK n (by omega)
        · exact hM n (by omega) c (by omega)
    obtain ⟨M,hM⟩ := both b
    exact ⟨max b M,fun n hn => (threshold_gt (by omega : b ≤ n)).mpr (hM n (by omega))⟩

end OWF.Univ
