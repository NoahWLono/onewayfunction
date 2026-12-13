import OWF.KeySmall

namespace OWF.Keys

/-- For any prescribed power d it suffices to exhibit a row whose useful
    input length m is in this window. The two cutoffs have different proofs.
    Too few input bits can be exhausted. The upper cutoff comes from a
    freely chosen polynomial increase in interpreter time. -/
def RowWindow (d b n : Nat) : Prop :=
  ∃ i : Nat, i ≤ n ∧ ∃ m : Nat, m ≤ n ∧
    n^d < 2^m ∧ (m+2)^d ≤ n ∧ 2^(key i m).length ≤ n^2 ∧
    ∀ c, c ≤ b → passes (key i m) c n

theorem window_iff (d : Nat) :
    (∀ b, ∃ N, ∀ n : Nat, N ≤ n → RowWindow d b n) ↔ TM.ExistsOWF := by
  constructor
  · intro h
    apply rows_iff.mp
    intro b
    obtain ⟨N,hN⟩ := h b
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨i,hi,m,hm,_,_,ha,hc⟩ := hN n hn
    exact (hasHardRow_iff b n).mpr ⟨i,hi,m,hm,ha,hc⟩
  · intro h b
    obtain ⟨f,hf⟩ := TM.existence_iff.mp h
    obtain ⟨i,p,hp,hd,hs⟩ := long_schedule hf d
    obtain ⟨c,C,hC⟩ := small_prefix d
    obtain ⟨M,hM⟩ := simultaneous hs (max c b)
    obtain ⟨K,hK⟩ := key_short i
    let L := max i (max M K)
    refine ⟨max C ((L+2)^p),fun n hn => ?_⟩
    obtain ⟨m,hm,hlo,hhi⟩ := Univ.cover p L n hp (by omega)
    unfold L at hm
    have hmn : m ≤ n := Nat.le_trans (by omega) (Nat.le_trans (Nat.le_pow hp) hlo)
    have ha := hK m n (by omega) hmn
    have hc := hM m n (by omega) hlo (Nat.le_of_lt hhi)
    refine ⟨i,by omega,m,hmn,?_,Nat.le_trans (Nat.pow_le_pow_right (by omega) hd) hlo,
      ha,fun j hj => hc j (by omega)⟩
    exact Nat.lt_of_not_ge (fun hle => hC n m i (by omega) hmn ha hle (hc c (by omega)))

end OWF.Keys
