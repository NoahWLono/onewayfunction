import OWF.WBlocks
import OWF.Codec
import OWF.UArith
import OWF.Growth

namespace OWF.Amp

def block (m i : Nat) (x : Bits) := (x.drop (m*i)).take m

theorem block_middle {m i : Nat} {u x v : Bits}
    (hu : u.length = m*i) (hx : x.length = m) :
    block m i (u ++ x ++ v) = x := by
  rw [block, List.append_assoc, ← hu, List.drop_left, ← hx, List.take_left]

theorem block_other {m i j : Nat} {u x y v : Bits}
    (hu : u.length = m*i) (hx : x.length = m) (hy : y.length = m) (hne : j ≠ i) :
    block m j (u ++ x ++ v) = block m j (u ++ y ++ v) := by
  unfold block
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hm := Nat.mul_le_mul_left m h
    rw [Nat.mul_succ] at hm
    have ho : m*j ≤ u.length := by omega
    have hb : m ≤ (u.drop (m*j)).length := by rw [List.length_drop]; omega
    rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length ho,
      List.drop_append_of_le_length ho, List.take_append_of_le_length hb,
      List.take_append_of_le_length hb]
  · have hm := Nat.mul_le_mul_left m h
    rw [Nat.mul_succ] at hm
    let d := m*j - (m*i+m)
    have tail (z : Bits) (hz : z.length = m) :
        (u ++ z ++ v).drop (m*j) = v.drop d := by
      have e : m*j = (u ++ z).length + d := by
        rw [List.length_append, hu, hz]
        unfold d
        omega
      rw [e, List.drop_append]
    rw [tail x hx, tail y hy]

theorem poly_block {X : Type} [Represent X] {a b : X → Nat} {z : X → Bits}
    (ha : UPoly a) (hb : UPoly b) (hz : Poly z) :
    Poly (fun x => block (a x) (b x) (z x)) := by
  simpa only [unary_length] using
    Poly.take.comp (Poly.pair ha (Poly.drop.comp (Poly.pair (ha.mul hb) hz)))

private def pack (f : Nat → Bits) : Nat → Bits
  | 0 => []
  | i+1 => joinB (f i) (pack f i)

private theorem pack_eq {f g : Nat → Bits} {n : Nat} :
    pack f n = pack g n ↔ ∀ i, i < n → f i = g i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    constructor
    · intro h i hi
      rw [pack, pack] at h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
      · simpa using congrArg fstB h
      · exact ih.mp (by simpa using congrArg sndB h) i hi'
    · intro h
      rw [pack, pack, h n (by omega), ih.mpr (fun i hi => h i (by omega))]

private theorem pack_bound {f : Nat → Bits} {c : Nat} (hf : ∀ i, (f i).length ≤ c)
    (n : Nat) : (pack f n).length ≤ n * (2*c+1) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, joinB_length, Nat.succ_mul n]
    have := hf n
    omega

private theorem poly_pack {X : Type} [Represent X] {n c : X → Nat} {f : X → Nat → Bits}
    (hn : UPoly n) (hc : UPoly c)
    (hf : Poly (fun p : X × Bits => f p.1 p.2.length)) (hb : ∀ x i, (f x i).length ≤ c x) :
    Poly (fun x => pack (f x) (n x)) := by
  let step := fun p : X × Bits × Bits => joinB (f p.1 p.2.1.length) p.2.2
  have hs : Poly step :=
    (hf.comp (Poly.fst.pair (Poly.fst.comp Poly.snd))).joinB (Poly.snd.comp Poly.snd)
  have he (x : X) (i : Nat) : indexed step x [] i = pack (f x) i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [indexed, step, unary_length, ih, pack]
  have h := poly_indexed hn (Poly.const [])
    (hn.mul (((UPoly.const 2).mul hc).add (UPoly.const 1))) hs (by
      intro x i hi
      rw [he]
      exact Nat.le_trans (pack_bound (hb x) i) (Nat.mul_le_mul_right _ hi))
  simpa only [he] using h

/-- Apply f independently to the m^(w+1) consecutive m-bit blocks,
    leaving the final padding unused. -/
def batch (f : Bits → Bits) (w : Nat) (x : Bits) : Bits :=
  let m := base w x.length
  pack (fun i => f (block m i x)) (m^(w+1))

def inject (f : Bits → Bits) (w i : Nat) (y x : Bits) : Bits :=
  let m := base w x.length
  pack (fun j => if j = i then y else f (block m j x)) (m^(w+1))

theorem batch_eq {f : Bits → Bits} {w i : Nat} {x z : Bits} (hl : x.length = z.length)
    (h : batch f w x = batch f w z) (hi : i < (base w x.length)^(w+1)) :
    f (block (base w x.length) i x) = f (block (base w x.length) i z) := by
  simp only [batch, ← hl] at h
  exact pack_eq.mp h i hi

theorem inject_eq {f : Bits → Bits} {w i : Nat} {x z y : Bits} (hl : x.length = z.length)
    (hy : y = f (block (base w x.length) i x))
    (hs : ∀ j, j < (base w x.length)^(w+1) → j ≠ i →
      block (base w x.length) j z = block (base w x.length) j x) :
    inject f w i y z = batch f w x := by
  simp only [batch, inject, ← hl]
  apply pack_eq.mpr
  intro j hj
  by_cases he : j = i
  · simp [he,hy]
  · simp [he,hs j hj he]

private theorem image_bound {f : Bits → Bits} {k : Nat}
    (h : ∀ x, (f x).length ≤ (x.length + 2)^k) (m i : Nat) (x : Bits) :
    (f (block m i x)).length ≤ (m + 2)^k := by
  have hm : (block m i x).length ≤ m := by
    rw [block, List.length_take]
    exact Nat.min_le_left _ _
  exact Nat.le_trans (h _) (Nat.pow_le_pow_left (Nat.add_le_add_right hm _) _)

theorem poly_batch {f : Bits → Bits} (hf : Poly f) (w : Nat) : Poly (batch f w) := by
  obtain ⟨k,hk⟩ := hf.length_bound
  apply poly_pack (f := fun x i => f (block (base w x.length) i x))
    ((poly_base w).pow (w+1)) (((poly_base w).add (UPoly.const 2)).pow k)
  · exact hf.comp (poly_block ((poly_base w).comp Poly.fst) (UPoly.len Poly.snd) Poly.fst)
  · exact fun x i => image_bound hk _ i x

theorem poly_inject {f : Bits → Bits} (hf : Poly f) (w : Nat) :
    Poly (fun p : Bits × Bits × Bits => inject f w p.1.length p.2.1 p.2.2) := by
  obtain ⟨k,hk⟩ := hf.length_bound
  let P := Bits × Bits × Bits
  have hx : Poly (fun p : P => p.2.2) := Poly.snd.comp Poly.snd
  have hy : Poly (fun p : P => p.2.1) := Poly.fst.comp Poly.snd
  have hm := (poly_base w).comp hx
  apply poly_pack (f := fun (p : P) j =>
    if j = p.1.length then p.2.1 else f (block (base w p.2.2.length) j p.2.2))
    (hm.pow (w+1)) (((hm.add (UPoly.const 2)).pow k).add (UPoly.len hy))
  · have hj : UPoly (fun p : P × Bits => p.2.length) := UPoly.len Poly.snd
    have h := Poly.branch (hj.eq (UPoly.len (Poly.fst.comp Poly.fst))) (hy.comp Poly.fst)
      (hf.comp (poly_block (hm.comp Poly.fst) hj (hx.comp Poly.fst)))
    simpa only [decide_eq_true_eq] using h
  · intro p j
    have := image_bound hk (base w p.2.2.length) j p.2.2
    split <;> omega

end OWF.Amp
