import OWF.ILHash

namespace OWF.IL

/-!
A sound recovery can fail to return the exact input either by reporting
failure or by returning a distinct preimage with the same digest. Count
the latter by a union bound over that input's fiber.
-/

private theorem scale_sum (xs : List Bits) (a : Nat) (g : Bits → Nat) :
    (xs.map (fun x => a * g x)).sum = a * (xs.map g).sum := by
  induction xs <;> simp [*, Nat.mul_add]

private theorem member_le {xs : List Bits} {x : Bits} (hx : x ∈ xs) (g : Bits → Nat) :
    g x ≤ total xs g := by
  unfold total
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih hx
      omega

private def collision (n k : Nat) (x z h : Bits) : Nat :=
  if x = z then 0 else if digest n k h x = digest n k h z then 1 else 0

/-- Unused seed bits multiply both sides by the same factor. -/
private theorem collision_bound {n k : Nat} (hk : k ≤ 2*n)
    {x z : Bits} (hx : x.length = n) (hz : z.length = n) :
    2^k * W (seedLen n) (collision n k x z) ≤ 2^(seedLen n) := by
  by_cases he : x = z
  · unfold collision
    simp only [he, ↓reduceIte, W_const, Nat.mul_zero, Nat.zero_le]
  have hsize : n*k ≤ seedLen n := Nat.mul_le_mul_left n hk
  let g := fun h => if hash n k h x = hash n k h z then 1 else 0
  have ht := W_prefix (n*k) (seedLen n - n*k) g
  rw [Nat.add_sub_of_le hsize] at ht
  have hcol : collision n k x z = (fun h => g (h.take (n*k))) := by
    funext h
    simp only [collision, he, ↓reduceIte, digest, g]
  rw [hcol, ht, Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (hash_collision k hx hz he))
  rw [← Nat.pow_add, Nat.sub_add_cancel hsize]
  exact Nat.le_refl _

private def collisionsAt (xs : List Bits) (n k : Nat) (x h : Bits) : Nat :=
  total xs (fun z => collision n k x z h)

/-- A union bound over all alternative preimages, with the size assumption
used only after summing the individual collision estimates. -/
private theorem union_collision {n k D : Nat} (hk : k ≤ 2*n)
    (xs : List Bits) (hxlen : ∀ z ∈ xs, z.length = n)
    (hsize : D * xs.length ≤ 2^k) {x : Bits} (hx : x.length = n) :
    D * W (seedLen n) (collisionsAt xs n k x) ≤ 2^(seedLen n) := by
  have hsum : 2^k * W (seedLen n) (collisionsAt xs n k x) ≤
      xs.length * 2^(seedLen n) := by
    unfold W collisionsAt total
    rw [sum_map_comm (words (seedLen n)) xs (fun h z => collision n k x z h),
      ← scale_sum]
    apply sum_map_le_length_mul
    intro z hz
    exact collision_bound hk hx (hxlen z hz)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := k) (by decide : 0 < 2))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left D hsum)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hsize

private theorem outcome_bound {f : Bits → Bits} {B : Recover} (hs : Sound f B)
    (n k : Nat) {x y : Bits} (hf : f x = y) (h r : Bits) :
    let z := call B n k (f x) h (digest n k h x) r
    (if z = x then 0 else 1) ≤ (if valid z then 0 else 1) +
      collisionsAt (fiber f n y) n k x h := by
  intro z
  by_cases he : z = x
  · rw [if_pos he]
    exact Nat.zero_le _
  rw [if_neg he]
  by_cases hv : valid z = true
  · rw [if_pos hv, Nat.zero_add]
    obtain ⟨hz,hf',hd⟩ := hs n k (f x) h (digest n k h x) r hv
    have hm : z ∈ fiber f n y := List.mem_filter.mpr
      ⟨mem_words.mpr hz, decide_eq_true (hf'.trans hf)⟩
    have hh := member_le hm (fun a => collision n k x a h)
    have hcol : collision n k x z h = 1 := by
      rw [collision, if_neg (Ne.symm he), if_pos hd.symm]
    exact Nat.le_trans (Nat.le_of_eq hcol.symm) hh
  · rw [if_neg hv]
    omega

private theorem loss_point {f : Bits → Bits} {B : Recover} (hs : Sound f B)
    (l n k D : Nat) (hk : k ≤ 2*n) (y : Bits)
    (hsize : D * (fiber f n y).length ≤ 2^k) {x : Bits} (hx : x ∈ fiber f n y) :
    D * loss f B l n k x ≤ D * error f B l n k x + mass l n := by
  have hlen : ∀ z ∈ fiber f n y, z.length = n :=
    fun _ hz => mem_words.mp (List.mem_filter.mp hz).1
  have hf : f x = y := of_decide_eq_true (List.mem_filter.mp hx).2
  have hc := union_collision hk _ hlen hsize (hlen x hx)
  have hbound : loss f B l n k x ≤ error f B l n k x +
      2^(tapeLen l n) * W (seedLen n) (collisionsAt (fiber f n y) n k x) := by
    apply Nat.le_trans (W_mono _ (fun h _ => W_mono _ (fun r _ =>
      outcome_bound hs n k hf h r)))
    unfold error W
    simp only [sum_map_add, List.map_const', List.sum_replicate_nat, words_length, scale_sum]
    exact Nat.le_refl _
  apply Nat.le_trans (Nat.mul_le_mul_left D hbound)
  rw [Nat.mul_add, Nat.mul_left_comm D, mass, Nat.mul_comm (2^(seedLen n))]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _

/-- On a fiber small enough for the chosen digest, an error fraction
at most 1/D gives an exact recovery loss fraction at most 2/D. These
are denominator-cleared inequalities and also hold on empty fibers. -/
theorem loss_bound {f : Bits → Bits} {B : Recover} (hs : Sound f B) (l n k D : Nat)
    (hk : k ≤ 2*n) (y : Bits) (hsize : D*(fiber f n y).length ≤ 2^k)
    (he : D*total (fiber f n y) (error f B l n k) ≤ (fiber f n y).length * mass l n) :
    D * total (fiber f n y) (loss f B l n k) ≤ 2 * (fiber f n y).length * mass l n := by
  have h := sum_map_mono (fiber f n y) (f := fun x => D * loss f B l n k x)
    (g := fun x => D * error f B l n k x + mass l n)
    (fun _ hx => loss_point hs l n k D hk y hsize hx)
  rw [sum_map_add, scale_sum, scale_sum, List.map_const', List.sum_replicate_nat] at h
  unfold total at he ⊢
  rw [Nat.mul_assoc]
  omega

end OWF.IL
