import OWF.BitChain

namespace OWF.BitGame

private theorem room (l n N : Nat) (h : N < (n+1)^2) :
    coins l N * n ≤ coins (2*l+1) n := by
  unfold coins
  rw [Nat.pow_succ _ (2*l),Nat.pow_mul]
  apply Nat.mul_le_mul _ (by omega)
  apply Nat.pow_le_pow_left
  rw [Nat.pow_two, Nat.succ_mul, Nat.mul_succ]
  rw [Nat.pow_two] at h
  omega

/-- Every successful short tape contributes to the full attack on
every extension. Multiplying through by the two tape counts compares
success probabilities without dividing. -/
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

/-- One attack tries all bit-simulation lengths through (n+1)² on
the same random tape. Since only verified preimages are retained,
one successful chain is enough. -/
theorem search {f : Bits → Bits} (hf : Poly f) {A : Test} (ha : Poly A) (l : Nat) :
    ∃ C : Attack, Poly C ∧ ∃ k : Nat, ∀ n N : Nat, n^2 ≤ N → N < (n+1)^2 →
      let b := coins l N
      W n (fun x => W (b*n) (fun r =>
        if IL.verifies f n (f x) (chain (nextBit A N) b (f x) [] r n) then 1 else 0)) *
          2^(coins k n) ≤ successes f C k n * 2^(b*n) := by
  obtain ⟨C,hC,hsearch⟩ := Univ.search (M := fun n => (n+1)^2) hf (poly_run ha l)
    (((UPoly.len Poly.ident).add (UPoly.const 1)).pow 2)
  refine ⟨C,hC,2*l+1,fun n N _ hhi => ?_⟩
  let b := coins l N
  apply extend f C _ n (b*n)
    (fun x r => IL.verifies f n (f x) (chain (nextBit A N) b (f x) [] r n)) (room l n N hhi)
  intro x r s hr hw
  have hs := hsearch n N (f x) (r ++ s) (Nat.le_of_lt hhi)
  simp only [unary_length] at hs
  have ht : chain (nextBit A N) b (f x) [] (r ++ s) n =
      chain (nextBit A N) b (f x) [] r n := by
    rw [← chain_take (nextBit A N) b (f x) [] (r ++ s) n]
    have he : (r ++ s).take (b*n) = r := by rw [← hr,List.take_left]
    rw [he]
  have hv := of_decide_eq_true hw
  rw [← ht] at hv
  exact hs hv.1 hv.2

end OWF.BitGame
