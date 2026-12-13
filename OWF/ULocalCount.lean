import OWF.UCount
import OWF.Local

namespace OWF.Univ

private theorem scaled_sum (t n c : Nat) {p : Bits → Nat}
    (h : ∀ x, x.length = n → 2 ^ t * p x ≤ c) :
    2 ^ t * W n p ≤ 2 ^ n * c := by
  rw [← W_const, ← W_const n c, W_swap t n (fun _ => p)]
  apply W_mono
  intro x hx
  rw [W_const]
  exact h x hx

/-- A bound on every m-bit input slice holds with the same success
    fraction after averaging over prefix, suffix and random tape. -/
theorem localized_count (f : Bits → Bits) (A : Attack) (m a b n q k : Nat)
    (hn : n = a + m + b)
    (h : ∀ u v r : Bits, u.length = a → v.length = b → r.length = coins k n →
      2 ^ Local.blocks m q * ((words m).filter
        (fun x => wins f A n r (f (u ++ x ++ v)))).length ≤ 2^m) :
    2^Local.blocks m q * successes f A k n ≤ trials k n := by
  unfold trials
  change 2^Local.blocks m q * W (coins k n) (hits f A n) ≤ _
  apply scaled_sum
  intro r hr
  let p := fun x => wins f A n r (f x)
  have he : hits f A n r = W n (fun x => if p x then 1 else 0) :=
    (sum_map_indicator (words n) p).symm
  have hn' : n = a + (m + b) := hn.trans (Nat.add_assoc _ _ _)
  rw [he, hn', Nat.pow_add, W_split]
  apply scaled_sum
  intro u hu
  rw [W_split, W_swap m b, Nat.add_comm m b, Nat.pow_add]
  apply scaled_sum
  intro v hv
  simp only [W, ← List.append_assoc, sum_map_indicator]
  exact h u v r hu hv hr

end OWF.Univ
