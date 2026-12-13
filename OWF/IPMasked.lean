import OWF.IPAgreement
import OWF.IPMask
import OWF.IPCut
import OWF.Difference

namespace OWF.IP

private theorem split_heads (n : Nat) (f : Bits → Nat) :
    W (n+1) f = W n (fun s => f (false :: s)) + W n (fun s => f (true :: s)) := by
  have app (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs <;> simp [*, Nat.add_assoc]
  simp only [W, words, List.map_append, List.map_map, Function.comp_def, app]

private theorem xor_cancel (v a b : Bool) : (a = (v ^^ b)) ↔ ((v ^^ a) = b) := by
  cases v <;> cases a <;> cases b <;> decide

/-- Fix the observed first bit. Predicting the original bit amounts to
    calculating the inner product, followed by a fixed output flip. -/
private theorem bound_head {G : Bits → Bool} {q k : Nat} (hg : Cuts q G) (hk : q+2 ≤ k)
    (a b : Bits) (v : Bool) :
    4 * W (4*k) (fun s => if G (a ++ (v::s) ++ b) = bit (mask (v::s)) 0 then 1 else 0) ≤
      3 * 2^(4*k) := by
  obtain ⟨F,hF,h⟩ := hg (a ++ [v]) b (2*k)
  rw [show 4*k = 2*k + 2*k by omega, W_split, Nat.pow_add]
  apply Nat.le_trans _ (agreement (flip hF v) hk)
  apply Nat.mul_le_mul_left
  apply W_mono
  intro x hx
  apply W_mono
  intro y hy
  rw [mask_eq _ _ _ (hx.trans hy.symm), h x y hx hy]
  simp only [List.append_assoc, List.singleton_append, List.cons_append,
    show ∀ c s, bit (c::s) 0 = c by intros; rfl, xor_cancel v]
  exact Nat.le_refl _

/-- The involution makes the observed first bit uniform and independent of
    the remaining bits. A protocol satisfying the cut restriction therefore
    obeys the agreement bound in every fixed surrounding context. -/
theorem masked_bound {G : Bits → Bool} {q k : Nat} (hg : Cuts q G) (hk : q+2 ≤ k)
    (a b : Bits) :
    4 * W (4*k+1) (fun x => if G (a ++ mask x ++ b) = bit x 0 then 1 else 0) ≤
      3 * 2^(4*k+1) := by
  rw [← mask_surj, split_heads, Nat.pow_succ]
  simp only [mask_mask]
  have hf := bound_head hg hk a b false
  have ht := bound_head hg hk a b true
  omega

end OWF.IP
