import OWF.RelModel

namespace OWF.Rel
open Oracle

/-- Every state reached from a bounded initial state stays within the clock's
bit budget. No complexity assumption on the oracle or the program is used. -/
theorem eval_length (P : Code) (F : Table) (x : Bits) :
    (eval P F x).length ≤ coins P.clock x.length := by
  have h (t : Nat) (s : Bits) (hs : s.length ≤ coins P.clock x.length) :
      (loop P F x s t).length ≤ coins P.clock x.length := by
    induction t generalizing s with
    | zero => exact hs
    | succ t ih =>
      rw [loop]
      apply ih
      simp [move]
      exact Nat.min_le_left _ _
  exact h _ [] (Nat.zero_le _)

/-- A perfect inverter at unboundedly many lengths violates security.
The returned preimage may have any length. -/
theorem excludes {F : Table} {f : Bits → Bits} {A : Attack} (ha : Attacks F A)
    (h : ∀ M : Nat, ∃ n : Nat, M ≤ n ∧
      ∀ x r : Bits, x.length = n → f (A (unary n, f x, r)) = f x) :
    ¬Secure F f := by
  intro hs
  obtain ⟨M,hM⟩ := hs A ha 0 0
  obtain ⟨n,hn,hall⟩ := h M
  have hit (r : Bits) : anyHits f A n r = 2^n := by
    unfold anyHits
    rw [List.filter_eq_self.mpr, words_length]
    intro x hx
    exact decide_eq_true (hall x r (mem_words.mp hx))
  have all : anySuccesses f A 0 n = trials 0 n := by
    unfold anySuccesses trials
    rw [show anyHits f A n = fun _ => 2 ^ n from funext hit, List.map_const',
      List.sum_replicate_nat, words_length]
  have hlt := hM n hn
  rw [Nat.pow_zero, Nat.one_mul, all] at hlt
  exact Nat.lt_irrefl _ hlt

end OWF.Rel
