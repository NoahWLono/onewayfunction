import OWF.Diagonal

namespace OWF

/-- Number of times an algorithm computes f correctly on uniform inputs,
    counting its private random tape independently. -/
def agreement (f : Bits → Bits) (A : Attack) (k n : Nat) : Nat :=
  ((words (coins k n)).map fun r =>
    ((words n).filter (fun x => decide (A (unary n,x,r) = f x))).length).sum

theorem agreement_le_successes {f : Bits → Bits} (hlen : ∀ x, (f x).length = x.length)
    (hinv : ∀ x, f (f x) = x) (A : Attack) (k n : Nat) :
    agreement f A k n ≤ successes f A k n := by
  apply sum_map_mono
  intro r _
  let good := (words n).filter (fun x => decide (A (unary n,x,r) = f x))
  change good.length ≤ hits f A n r
  rw [← List.length_map (f := f)]
  apply nodup_length_le_of_subset
  · unfold List.Nodup
    rw [List.pairwise_map]
    have hd : good.Nodup := (words_nodup n).sublist List.filter_sublist
    apply List.Pairwise.imp _ hd
    intro a b hab he
    exact hab (by simpa only [hinv] using congrArg f he)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hx,he⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨by simpa [hlen] using hx,
      by simp [wins, hinv, of_decide_eq_true he, hlen, mem_words.mp hx]⟩

theorem Secure.negligible_agreement {f : Bits → Bits} (hf : Secure f)
    (hlen : ∀ x, (f x).length = x.length) (hinv : ∀ x, f (f x) = x)
    (A : Attack) (ha : Poly A) (k d : Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → n ^ d * agreement f A k n < trials k n := by
  obtain ⟨N,hN⟩ := hf A ha k d
  exact ⟨N, fun n hn => Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (agreement_le_successes hlen hinv A k n)) (hN n hn)⟩

end OWF
