import OWF.Scalar
import OWF.ShortList

namespace OWF.Univ

theorem request_long {x : Bits} {n c : Nat} (hx : x.length = n) (hn : 4 ≤ n)
    (hc : c ≤ 2) (r : Bits) : coins c n ≤ (request (unary n) (universal x) r).length := by
  have h : n*n ≤ (universal x).length := by
    simpa only [hx] using product_length_lower VM.eval x
  apply Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < n+2) hc)
  simp only [request,joinB_length,unary_length,Nat.pow_two,Nat.add_mul,Nat.mul_add]
  have := Nat.mul_le_mul_left n hn
  omega

/-- The same search, using f for candidate verification. -/
def solverFor (f : Bits → Bits) (c : Nat) : Attack :=
  scan f (fun p => scan f (simulate c) id
    (p.1.1,p.1.2.1,p.1.2.2.take p.2.length)) (coins c)

@[simp] theorem solverFor_U (c : Nat) : solverFor universal c = solver c := rfl

theorem poly_solverFor {f : Bits → Bits} (hf : Poly f) (c : Nat) : Poly (solverFor f c) := by
  have h := poly_scan (M := id) hf (poly_simulate c) (UPoly.len Poly.ident)
  apply poly_scan hf _ (poly_coins c)
  exact h.comp ((Poly.fst.comp Poly.fst).pair
    ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair
      (Poly.take.comp (Poly.snd.pair (Poly.snd.comp (Poly.snd.comp Poly.fst))))))

/-- Until the simulator can pass the unary length header, its candidates
    for successful inversion are independent of the challenge and tape.
    Verification itself is still allowed to see the full challenge. -/
theorem blind_pool_for (f : Bits → Bits) {n c : Nat} (hn : 0 < n)
    (hl : ∀ x : Bits, x.length = n → ∀ r : Bits,
      coins c n ≤ (request (unary n) (f x) r).length) :
    ∃ xs : List Bits, xs.length = n+1 ∧ ∀ x r : Bits, x.length = n →
      wins f (solverFor f c) n r (f x) = true →
      solverFor f c (unary n,f x,r) ∈ xs := by
  let gen (i : Nat) := VM.eval (unary (coins c n),unary i,unary (coins c n))
  let inner := scan f (simulate c) id
  let trial : Trial := fun p => inner (p.1.1,p.1.2.1,p.1.2.2.take p.2.length)
  refine ⟨(List.range (n+1)).map gen, by simp,fun x r hx hw => ?_⟩
  obtain ⟨j,_,hj⟩ := scan_sound f trial (coins c) n (f x) r hw hn
  change solverFor f c _ = _ at hj
  simp only [trial,unary_length] at hj
  have hw' : wins f inner n (r.take j) (f x) = true := by
    unfold wins at *
    rw [hj] at hw
    exact hw
  obtain ⟨i,hi,he⟩ := scan_sound f (simulate c) id n (f x) (r.take j) hw' hn
  change inner _ = _ at he
  simp only [simulate,unary_length] at he
  refine List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),?_⟩
  rw [hj,he]
  exact VM.eval_blind _ _ _ _ (by simp) (hl _ hx _)

theorem blind_pool {n c : Nat} (hn : 4 ≤ n) (hc : c ≤ 2) :
    ∃ xs : List Bits, xs.length = n+1 ∧ ∀ x r : Bits, x.length = n →
      wins universal (solver c) n r (universal x) = true →
      solver c (unary n,universal x,r) ∈ xs :=
  blind_pool_for universal (by omega : 0 < n) (fun _ hx => request_long hx hn hc)

/-- An unconditional but representation-dependent bound on the first
    three simulator budgets. -/
theorem first_clocks (d : Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → ∀ c, c ≤ 2 →
      n^d * successes universal (solver c) c n < trials c n := by
  obtain ⟨N,hN⟩ := short_list d
  refine ⟨max N 4,fun n hn c hc => ?_⟩
  obtain ⟨xs,hl,h⟩ := blind_pool (n := n) (by omega) hc
  exact hN n (by omega) _ _ xs (Nat.le_of_eq hl) (fun x r hx _ => h x r hx)

theorem eventually_above_two : ∃ N, ∀ n : Nat, N ≤ n → 2 < threshold n := by
  obtain ⟨N,hN⟩ := first_clocks 1
  refine ⟨max N 2,fun n hn => (threshold_gt (by omega : 2 ≤ n)).mpr ?_⟩
  intro c hc
  have hh := hN n (by omega) c hc
  rw [Nat.pow_one] at hh
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2 ≤ n by omega)) (Nat.le_of_lt hh)

end OWF.Univ
