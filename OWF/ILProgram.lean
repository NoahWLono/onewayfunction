import OWF.ILBase

namespace OWF.IL

/-! An efficient implementation of the nested sweep. The outer loop
selects a hash length and the inner loop retries that length on fresh
blocks. Neither loop needs to keep a history of previous attempts. -/

private theorem retry_length {B : Recover}
    (hc : ∀ n j y h u r, (call B n j y h u r).length ≤ n)
    (b n j : Nat) (y prev r : Bits) (t : Nat) :
    (retry b (single B n y j) prev r t).length ≤ max n prev.length := by
  induction t with
  | zero => exact Nat.le_max_right _ _
  | succ t ih =>
    rw [retry, update]
    split
    · exact Nat.le_trans (hc n j y _ _ _) (Nat.le_max_left _ _)
    · exact ih

private theorem sweep_length {B : Recover}
    (hc : ∀ n j y h u r, (call B n j y h u r).length ≤ n)
    (b t n : Nat) (y r : Bits) (j : Nat) :
    (sweep b t (single B n y) r j).length ≤ n := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [sweep]
    exact Nat.le_trans (retry_length hc _ _ _ _ _ _ _) (Nat.max_le.mpr ⟨Nat.le_refl _, ih⟩)

section

variable {X : Type} [Represent X]

private theorem takeP {n : X → Nat} {x : X → Bits} (hn : UPoly n) (hx : Poly x) :
    Poly (fun p => (x p).take (n p)) := by
  simpa only [unary_length] using Poly.take.comp (Poly.pair hn hx)

private theorem dropP {n : X → Nat} {x : X → Bits} (hn : UPoly n) (hx : Poly x) :
    Poly (fun p => (x p).drop (n p)) := by
  simpa only [unary_length] using Poly.drop.comp (Poly.pair hn hx)

private theorem blockP {b j : X → Nat} {r : X → Bits}
    (hb : UPoly b) (hj : UPoly j) (hr : Poly r) :
    Poly (fun p => block (b p) (j p) (r p)) :=
  takeP hb (dropP (hb.mul hj) hr)

private theorem updateP {x prev : X → Bits} (hx : Poly x) (hp : Poly prev) :
    Poly (fun p => update (x p) (prev p)) := by
  have he : (fun p => update (x p) (prev p)) =
      (fun p => if decide (x p = []) then prev p else x p) := by
    funext p
    cases h : x p <;> simp [update, valid]
  rw [he]
  exact Poly.branch (Poly.eqB.comp (hx.pair (Poly.const []))) hp hx

private theorem seedLenP {n : X → Nat} (hn : UPoly n) :
    UPoly (fun p => seedLen (n p)) :=
  hn.mul ((UPoly.const 2).mul hn)

private theorem widthP (l : Nat) {n : X → Nat} (hn : UPoly n) :
    UPoly (fun p => width l (n p)) :=
  ((seedLenP hn).add ((UPoly.const 2).mul hn)).add (((hn.pow 3).add (UPoly.const 2)).pow l)

private theorem singleP {B : Recover} (hb : Poly B) {n j : X → Nat} {y r : X → Bits}
    (hn : UPoly n) (hy : Poly y) (hj : UPoly j) (hr : Poly r) :
    Poly (fun p => single B (n p) (y p) (j p) (r p)) := by
  have hd := dropP (seedLenP hn) hr
  exact hb.comp (Poly.pair hn (Poly.pair hj (hy.pair
    ((takeP (seedLenP hn) hr).pair ((takeP hj hd).pair (dropP ((UPoly.const 2).mul hn) hd))))))

private theorem retryP {B : Recover} (hb : Poly B)
    (hc : ∀ n j y h u r, (call B n j y h u r).length ≤ n)
    {b n j t : X → Nat} {y prev r : X → Bits} (hw : UPoly b)
    (hn : UPoly n) (hy : Poly y) (hj : UPoly j) (hp : Poly prev) (hr : Poly r)
    (ht : UPoly t) :
    Poly (fun p => retry (b p) (single B (n p) (y p) (j p)) (prev p) (r p) (t p)) := by
  let step := fun z : X × Bits × Bits =>
    update (single B (n z.1) (y z.1) (j z.1)
      (block (b z.1) z.2.1.length (r z.1))) z.2.2
  have hs : Poly step :=
    updateP (singleP hb (hn.comp Poly.fst) (hy.comp Poly.fst) (hj.comp Poly.fst)
      (blockP (hw.comp Poly.fst) (UPoly.len (Poly.fst.comp Poly.snd)) (hr.comp Poly.fst)))
      (Poly.snd.comp Poly.snd)
  have he (x : X) (i : Nat) : indexed step x (prev x) i =
      retry (b x) (single B (n x) (y x) (j x)) (prev x) (r x) i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [indexed, step, unary_length, ih, retry]
  have h := poly_indexed ht hp (hn.add (UPoly.len hp)) hs (by
    intro x i _
    rw [he]
    apply Nat.le_trans (retry_length hc _ _ _ _ _ _ _)
    omega)
  simpa only [he] using h

private theorem sweepP {B : Recover} (hb : Poly B)
    (hc : ∀ n j y h u r, (call B n j y h u r).length ≤ n)
    {b n t j : X → Nat} {y r : X → Bits} (hw : UPoly b) (ht : UPoly t)
    (hn : UPoly n) (hy : Poly y) (hr : Poly r) (hj : UPoly j) :
    Poly (fun p => sweep (b p) (t p) (single B (n p) (y p)) (r p) (j p)) := by
  let step := fun z : X × Bits × Bits =>
    retry (b z.1) (single B (n z.1) (y z.1) z.2.1.length) z.2.2
      (block (b z.1 * t z.1) z.2.1.length (r z.1)) (t z.1)
  have hi : UPoly (fun z : X × Bits × Bits => z.2.1.length) :=
    UPoly.len (Poly.fst.comp Poly.snd)
  have hs : Poly step :=
    retryP hb hc (hw.comp Poly.fst) (hn.comp Poly.fst) (hy.comp Poly.fst) hi
      (Poly.snd.comp Poly.snd) (blockP ((hw.mul ht).comp Poly.fst) hi (hr.comp Poly.fst))
      (ht.comp Poly.fst)
  have he (x : X) (i : Nat) : indexed step x [] i =
      sweep (b x) (t x) (single B (n x) (y x)) (r x) i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [indexed, step, unary_length, ih, sweep]
  have h := poly_indexed hj (Poly.const []) hn hs (by
    intro x i _
    rw [he]
    exact sweep_length hc _ _ _ _ _ _)
  simpa only [he] using h

private theorem requiredP (l e : Nat) {n : X → Nat} (hn : UPoly n) :
    UPoly (fun p => width l (n p) * (n p+2)^e * (2*n p+1)) :=
  ((widthP l hn).mul ((hn.add (UPoly.const 2)).pow e)).mul
    (((UPoly.const 2).mul hn).add (UPoly.const 1))

end

/-- One fixed exponent covers every input length. The resulting program
    ignores the excess bits of its random tape. -/
theorem sampler {B : Recover} (hb : Poly B)
    (hc : ∀ n j y h u r, (call B n j y h u r).length ≤ n) (l e : Nat) :
    ∃ A : Attack, Poly A ∧ ∃ k : Nat, ∀ n : Nat,
      width l n * (n+2)^e * (2*n+1) ≤ coins k n ∧ ∀ y r : Bits,
      A (unary n,y,r) =
        sweep (width l n) ((n+2)^e) (single B n y)
          (r.take (width l n * (n+2)^e * (2*n+1))) (2*n+1) := by
  have ht : Poly (fun x : Bits => unary (width l x.length * (x.length+2)^e * (2*x.length+1))) :=
    requiredP l e (UPoly.len Poly.ident)
  obtain ⟨k,hk⟩ := ht.length_bound
  have hn : UPoly (fun p : Bits × Bits × Bits => p.1.length) := UPoly.len Poly.fst
  have ha := sweepP hb hc (widthP l hn) ((hn.add (UPoly.const 2)).pow e)
    hn (Poly.fst.comp Poly.snd) (takeP (requiredP l e hn) (Poly.snd.comp Poly.snd))
    (((UPoly.const 2).mul hn).add (UPoly.const 1))
  refine ⟨_,ha,k,fun n => ⟨?_,fun y r => ?_⟩⟩
  · simpa only [coins, unary_length] using hk (unary n)
  · simp only [unary_length]

end OWF.IL
