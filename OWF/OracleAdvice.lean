import OWF.OraclePredict
import OWF.KeyBands

namespace OWF.Oracle

private def header (a : Bits) := joinB (codeAt a.length) a

private def readKey (n : Nat) (s : Bits) := (sndB s).take (Keys.index n (fstB s))

private theorem decode {a : Bits} {n : Nat} (ha : a.length ≤ n) (z : Bits) :
    readKey n (header a ++ z) = a := by
  have he : header a ++ z = joinB (codeAt a.length) (a ++ z) := by
    simp [header,joinB,List.append_assoc]
  rw [readKey,he,sndB_joinB,fstB_joinB,Keys.index_code _ _ ha,List.take_left]

/-- Guess the advice by a prefix code, then sample from a fiber
of the proposed evaluator. Both searches may use unlimited time. -/
def advised (g : Table) : Strategy where
  exponent := 0
  tapes n := 3*n+1+n
  tree n s := predictTree (fun x => g (joinB (readKey n s) x)) n (s.drop (3*n+1))

private theorem padding (g F : Table) (a : Bits) (n pad : Nat) (ha : a.length ≤ n)
    (hp : (header a).length + pad = 3*n+1) :
    2^pad * W n (fun r => payoff (predictTree (fun x => g (joinB a x)) n r) n F) ≤
      count (advised g) n F := by
  let f := fun s => payoff ((advised g).tree n s) n F
  change _ ≤ W (3*n+1+n) f
  rw [← hp,Nat.add_assoc,W_split]
  apply Nat.le_trans _ (Diagonal.term_le (mem_words.mpr (rfl : (header a).length = _))
    (fun s => W (pad+n) (fun r => f (s++r))))
  rw [W_split,← W_const]
  apply W_mono
  intro t ht
  apply W_mono
  intro r _
  have hr : (header a ++ (t ++ r)).drop (3*n+1) = r := by
    rw [← List.append_assoc,← hp,← ht,← List.length_append,List.drop_left]
  simp only [f,advised,decode ha,hr,Nat.le_refl]

theorem advice_bound (g F : Table) (a : Bits) (n : Nat) (ha : a.length ≤ n)
    (hc : count (advised g) n F ≤ loss n * meanBound (advised g) n) :
    (matchesAt F (fun x => g (joinB a x)) n)^2 ≤
    12 * loss n * (a.length+1)^2 * 2^(a.length+n) := by
  let b := (header a).length
  have hb : b ≤ 3*n+1 := by
    unfold b header
    rw [joinB_length]
    have := codeAt_length_le a.length
    omega
  let pad := 3*n+1-b
  have hp : b + pad = 3*n+1 := by unfold pad; omega
  have scale : 2^b ≤ (a.length+1)^2 * 2 * 2^a.length := by
    unfold b header
    rw [joinB_length, Nat.pow_add, Nat.pow_succ,Nat.mul_comm 2 (codeAt a.length).length,
      Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Keys.codeAt_size _) 2))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := pad))
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (prediction_bound F (fun x => g (joinB a x)) n)
    _ ≤ 2 * (loss n * meanBound (advised g) n) := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (padding g F a n pad ha hp) hc)
    _ = 2^b * (6 * loss n * 2^pad * 2^n) := by
      change 2 * (loss n * (2^(3*n+1+n) * ((n+2)^0+2))) = _
      rw [Nat.pow_zero,← hp,Nat.pow_add,Nat.pow_add,show (1:Nat)+2 = 3 by decide,
        show (6:Nat) = 2*3 by decide]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ scale
    _ = _ := by
      rw [Nat.pow_add 2 a.length n,show (12:Nat) = 2*6 by decide]
      ac_rfl

end OWF.Oracle
