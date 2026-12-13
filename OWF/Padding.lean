import OWF.FirstClocks

namespace OWF.Univ

/-- A deliberately easy control experiment with a long public header. -/
def control (K : Nat) (x : Bits) := unary (coins K x.length) ++ x

def strip (K : Nat) : Attack := fun p => p.2.1.drop (coins K p.1.length)

theorem poly_control (K : Nat) : Poly (control K) :=
  Poly.append.comp (Poly.pair (poly_coins K) Poly.ident)

theorem poly_strip (K : Nat) : Poly (strip K) := by
  have h : UPoly (fun p : Bits × Bits × Bits => coins K p.1.length) :=
    (poly_coins K).comp Poly.fst
  simpa only [unary_length] using Poly.drop.comp (Poly.pair h (Poly.fst.comp Poly.snd))

theorem strip_exact (K n : Nat) (x r : Bits) (hx : x.length = n) :
    strip K (unary n,control K x,r) = x := by
  simp only [strip,control,unary_length,hx]
  simpa only [unary_length] using List.drop_left (l₁ := unary (coins K n)) (l₂ := x)

theorem control_easy (K : Nat) : ¬ Secure (control K) := by
  intro h
  obtain ⟨N,hN⟩ := h (strip K) (poly_strip K) 0 0
  have hh := hN N (Nat.le_refl _)
  have he : hits (control K) (strip K) N = fun _ => 2^N := by
    funext r
    unfold hits
    rw [List.filter_eq_self.mpr, words_length]
    intro x hx
    simp [wins,strip_exact K N x r (mem_words.mp hx),mem_words.mp hx]
  simp [successes,he,List.map_const',List.sum_replicate_nat,trials] at hh

theorem control_bound (K c n : Nat) (hc : c ≤ K) (hn : 0 < n) :
    successes (control K) (solverFor (control K) c) c n ≤ 2 ^ coins c n * (n+1) := by
  have hl (x : Bits) (hx : x.length = n) (r : Bits) :
      coins c n ≤ (request (unary n) (control K x) r).length := by
    have : coins c n ≤ coins K n := Nat.pow_le_pow_right (by omega) hc
    simp only [request,joinB_length,control,unary_length,List.length_append,hx]
    omega
  obtain ⟨xs,hlen,h⟩ := blind_pool_for (control K) hn hl
  unfold successes
  rw [← words_length (coins c n)]
  apply sum_map_le_length_mul
  intro r _
  apply Nat.le_trans _ (Nat.le_of_eq hlen)
  apply nodup_length_le_of_subset ((words_nodup n).sublist List.filter_sublist)
  intro x hx
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  let z := solverFor (control K) c (unary n,control K x,r)
  have hz : z.length = n ∧ control K z = control K x := of_decide_eq_true hw
  have he : z = x := by
    rw [← strip_exact K n z r hz.1, hz.2, strip_exact K n x r (mem_words.mp hx)]
  exact he ▸ (show z ∈ xs from h x r (mem_words.mp hx) hw)

/-- Any preassigned finite collection of initial simulator budgets can
    fail on a function whose inverse merely deletes a known prefix. -/
theorem finite_clock_control (K : Nat) :
    ∃ f : Bits → Bits, Poly f ∧ ¬ Secure f ∧
    ∀ d : Nat, ∃ N, ∀ n : Nat, N ≤ n → ∀ c, c ≤ K →
      n^d * successes f (solverFor f c) c n < trials c n := by
  refine ⟨control K, poly_control K, control_easy K, fun d => ?_⟩
  obtain ⟨M,hM⟩ := exp_dominates (d+1)
  refine ⟨max M 1,fun n hn c hc => ?_⟩
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (control_bound K c n hc (by omega)))
  rw [Nat.mul_left_comm]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
  have h := hM n (by omega)
  rw [Nat.pow_succ, Nat.mul_left_comm] at h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (show n+1 ≤ 2*n by omega)) h

end OWF.Univ
