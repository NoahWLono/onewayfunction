import OWF.UArith
import OWF.Codec

namespace OWF.Univ

def offset (i j : Nat) := ((i+j)*(i+j)+i)*((i+j)*(i+j)+i)

def slice (i j : Nat) (x : Bits) := (x.drop (offset i j)).take j

private def row (f : Nat → Bits) (s : Bits) : Nat → Bits
  | 0 => s
  | j+1 => joinB (f j) (row f s j)

private def grid (f : Nat → Nat → Bits) (n : Nat) : Nat → Bits
  | 0 => []
  | i+1 => row (f i) (grid f n i) n

private def field (E : Bits × Bits × Bits → Bits) (x : Bits) (i j : Nat) :=
  E (unary x.length, unary i, slice i j x)

/-- Pack each successive evaluation on the left. The accumulator on
    the right of the pair has no encoding overhead. -/
def product (E : Bits × Bits × Bits → Bits) (x : Bits) : Bits :=
  grid (field E x) x.length x.length

def replace (E : Bits × Bits × Bits → Bits) (i j : Nat) (y x : Bits) : Bits :=
  grid (fun a b => if (a,b) = (i,j) then y else field E x a b) x.length x.length

private theorem row_eq {f g : Nat → Bits} {s t : Bits} {n : Nat} :
    row f s n = row g t n ↔ s = t ∧ ∀ j, j < n → f j = g j := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    constructor
    · intro h
      rw [row, row] at h
      have hf : f n = g n := by simpa using congrArg fstB h
      have ht : row f s n = row g t n := by simpa using congrArg sndB h
      obtain ⟨he, hall⟩ := ih.mp ht
      refine ⟨he, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · exact hf
      · exact hall j hj'
    · rintro ⟨he, hall⟩
      rw [row, row, hall n (by omega), ih.mpr ⟨he, fun j hj => hall j (by omega)⟩]

private theorem grid_eq {f g : Nat → Nat → Bits} {n m : Nat} :
    grid f n m = grid g n m ↔ ∀ i j, i < m → j < n → f i j = g i j := by
  induction m with
  | zero => simp [grid]
  | succ m ih =>
    rw [grid, grid, row_eq, ih]
    constructor
    · rintro ⟨h,hm⟩ i j hi hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
      · exact hm j hj
      · exact h i j hi' hj
    · intro h
      exact ⟨fun i j hi hj => h i j (by omega) hj, fun j hj => h m j (by omega) hj⟩

theorem product_eq {E : Bits × Bits × Bits → Bits} {x z : Bits}
    (hlen : x.length = z.length) (h : product E x = product E z)
    {i j : Nat} (hi : i < x.length) (hj : j < x.length) :
    E (unary x.length, unary i, slice i j x) = E (unary z.length, unary i, slice i j z) := by
  unfold product at h
  rw [← hlen] at h
  exact grid_eq.mp h i j hi hj

theorem replace_eq {E : Bits × Bits × Bits → Bits} {i j : Nat} {x z y : Bits}
    (hlen : x.length = z.length) (hy : y = E (unary x.length, unary i, slice i j x))
    (hs : ∀ a b, a < x.length → b < x.length → (a,b) ≠ (i,j) → slice a b z = slice a b x) :
    replace E i j y z = product E x := by
  unfold product replace
  rw [← hlen]
  apply grid_eq.mpr
  intro a b ha hb
  split
  · next he => obtain ⟨rfl,rfl⟩ := Prod.mk.inj he; exact hy
  · next he => simp only [field, ← hlen, hs a b ha hb he]

private theorem row_bound {f : Nat → Bits} {c : Nat} (hf : ∀ j, (f j).length ≤ c)
    (s : Bits) (n : Nat) : (row f s n).length ≤ n * (2*c+1) + s.length := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row, joinB_length, Nat.succ_mul n]
    have := hf n
    omega

private theorem grid_bound {f : Nat → Nat → Bits} {c : Nat}
    (hf : ∀ i j, (f i j).length ≤ c) (n m : Nat) :
    (grid f n m).length ≤ m * (n * (2*c+1)) := by
  induction m with
  | zero => simp [grid]
  | succ m ih =>
    rw [grid, Nat.succ_mul]
    have := row_bound (hf m) (grid f n m) n
    omega

section
variable {X : Type} {n c : X → Nat} {f : X → Nat → Nat → Bits}

private def stepRow (f : X → Nat → Nat → Bits) (p : (X × Bits × Bits) × Bits × Bits) :=
  joinB (f p.1.1 p.1.2.1.length p.2.1.length) p.2.2

private theorem stepRow_eq (f : X → Nat → Nat → Bits) (p : X × Bits × Bits) (j : Nat) :
    indexed (stepRow f) p p.2.2 j = row (f p.1 p.2.1.length) p.2.2 j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [indexed, stepRow, unary_length, ih, row]

private def stepGrid (f : X → Nat → Nat → Bits) (n : X → Nat) (p : X × Bits × Bits) :=
  row (f p.1 p.2.1.length) p.2.2 (n p.1)

private theorem stepGrid_eq (f : X → Nat → Nat → Bits) (n : X → Nat) (x : X) (i : Nat) :
    indexed (stepGrid f n) x [] i = grid (f x) (n x) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [indexed, stepGrid, unary_length, ih, grid]

variable [Represent X]

private theorem poly_grid (hn : UPoly n) (hc : UPoly c)
    (hf : Poly (fun p : X × Bits × Bits => f p.1 p.2.1.length p.2.2.length))
    (hb : ∀ x i j, (f x i j).length ≤ c x) :
    Poly (fun x => grid (f x) (n x) (n x)) := by
  have hr : Poly (stepRow f) :=
    Poly.joinB (hf.comp ((Poly.fst.comp Poly.fst).pair
      (((Poly.fst.comp Poly.snd).comp Poly.fst).pair (Poly.fst.comp Poly.snd))))
      (Poly.snd.comp Poly.snd)
  have ha : UPoly (fun x => n x * (2 * c x + 1)) :=
    hn.mul (((UPoly.const 2).mul hc).add (UPoly.const 1))
  have hg : Poly (stepGrid f n) := by
    have h := poly_indexed (hn.comp Poly.fst) (Poly.snd.comp Poly.snd)
      ((ha.comp Poly.fst).add (UPoly.len (Poly.snd.comp Poly.snd))) hr (by
        intro p i hi
        rw [stepRow_eq]
        exact Nat.le_trans (row_bound (hb p.1 p.2.1.length) p.2.2 i)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _))
    simpa only [stepRow_eq] using h
  have h := poly_indexed hn (Poly.const []) (hn.mul ha) hg (by
    intro x i hi
    rw [stepGrid_eq]
    exact Nat.le_trans (grid_bound (hb x) (n x) i) (Nat.mul_le_mul_right _ hi))
  simpa only [stepGrid_eq] using h

theorem poly_offset {a b : X → Nat} (ha : UPoly a) (hb : UPoly b) :
    UPoly (fun x => offset (a x) (b x)) := by
  have hc := ((ha.add hb).mul (ha.add hb)).add ha
  exact hc.mul hc

theorem poly_slice {a b : X → Nat} {z : X → Bits} (ha : UPoly a) (hb : UPoly b) (hz : Poly z) :
    Poly (fun x => slice (a x) (b x) (z x)) := by
  simpa only [unary_length] using
    Poly.take.comp (Poly.pair hb (Poly.drop.comp (Poly.pair (poly_offset ha hb) hz)))

private theorem poly_field {a b : X → Nat} {z : X → Bits} {E : Bits × Bits × Bits → Bits}
    (he : Poly E) (ha : UPoly a) (hb : UPoly b) (hz : Poly z) :
    Poly (fun x => field E (z x) (a x) (b x)) :=
  he.comp ((Poly.size.comp hz).pair (Poly.pair ha (poly_slice ha hb hz)))

end

theorem poly_product {E : Bits × Bits × Bits → Bits} (he : Poly E)
    (hl : ∀ p, (E p).length ≤ p.1.length) : Poly (product E) := by
  apply poly_grid (f := field E)
    (UPoly.len Poly.ident) (UPoly.len Poly.ident)
  · exact poly_field he (UPoly.len (Poly.fst.comp Poly.snd))
      (UPoly.len (Poly.snd.comp Poly.snd)) Poly.fst
  · intro x i j
    simpa only [unary_length] using hl (unary x.length, unary i, slice i j x)

theorem poly_replace {E : Bits × Bits × Bits → Bits} (he : Poly E)
    (hl : ∀ p, (E p).length ≤ p.1.length) :
    Poly (fun p : Bits × Bits × Bits × Bits =>
      replace E p.1.length p.2.1.length p.2.2.1 p.2.2.2) := by
  let P := Bits × Bits × Bits × Bits
  let f (p : P) (i j : Nat) := if (i,j) = (p.1.length,p.2.1.length)
    then p.2.2.1 else field E p.2.2.2 i j
  have hx : Poly (fun p : P => p.2.2.2) := Poly.snd.comp (Poly.snd.comp Poly.snd)
  have hy : Poly (fun p : P => p.2.2.1) := Poly.fst.comp (Poly.snd.comp Poly.snd)
  apply poly_grid (f := f) (UPoly.len hx) ((UPoly.len hx).add (UPoly.len hy))
  · have hi : UPoly (fun p : P × Bits × Bits => p.2.1.length) :=
      UPoly.len (Poly.fst.comp Poly.snd)
    have hj : UPoly (fun p : P × Bits × Bits => p.2.2.length) :=
      UPoly.len (Poly.snd.comp Poly.snd)
    have h := Poly.branch ((hi.eq (UPoly.len (Poly.fst.comp Poly.fst))).conj
        (hj.eq (UPoly.len ((Poly.fst.comp Poly.snd).comp Poly.fst))))
      (hy.comp Poly.fst) (poly_field he hi hj (hx.comp Poly.fst))
    simpa [f] using h
  · intro p i j
    have h : (field E p.2.2.2 i j).length ≤ p.2.2.2.length := by
      simpa only [unary_length] using hl (unary p.2.2.2.length, unary i, slice i j p.2.2.2)
    unfold f
    split <;> omega

private theorem row_context (f : Nat → Bits) (s : Bits) (n : Nat) :
    row f s n = row f [] n ++ s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row, row, ih]; simp only [joinB, List.append_assoc]

private theorem row_affine (f : Nat → Bits) (s : Bits) (j n m : Nat) (hj : j < n) :
    ∃ u v : Bits, ∀ y : Bits, y.length = m →
      row (fun b => if b = j then y else f b) s n = u ++ y ++ v := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = j
    · subst n
      refine ⟨unary m ++ [false], row f s j, fun y hy => ?_⟩
      have hr : row (fun b => if b = j then y else f b) s j = row f s j :=
        row_eq.mpr ⟨rfl, fun b hb => if_neg (Nat.ne_of_lt hb)⟩
      rw [row, hr, if_pos rfl, joinB, hy]
    · obtain ⟨u,v,h⟩ := ih (by omega)
      refine ⟨joinB (f n) u, v, fun y hy => ?_⟩
      rw [row, if_neg he, h y hy]
      simp only [joinB, List.append_assoc]

private theorem grid_affine (f : Nat → Nat → Bits) (i j l n m : Nat)
    (hi : i < l) (hj : j < n) :
    ∃ u v : Bits, ∀ y : Bits, y.length = m →
      grid (fun a b => if (a,b) = (i,j) then y else f a b) n l = u ++ y ++ v := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases he : l = i
    · subst l
      obtain ⟨u,v,h⟩ := row_affine (f i) (grid f n i) j n m hj
      refine ⟨u,v,fun y hy => ?_⟩
      have hg : grid (fun a b => if (a,b) = (i,j) then y else f a b) n i = grid f n i := by
        apply grid_eq.mpr
        intro a b ha _
        simp [Nat.ne_of_lt ha]
      rw [grid, hg]
      simpa using h y hy
    · obtain ⟨u,v,h⟩ := ih (by omega)
      refine ⟨row (f l) [] n ++ u, v, fun y hy => ?_⟩
      rw [grid, h y hy]
      have hf : (fun b => if (l,b) = (i,j) then y else f l b) = f l := by
        funext b
        simp [he]
      rw [hf, row_context]
      simp only [List.append_assoc]

/-- Fixing the length of the substituted field fixes both sides of its
    encoding. The supplied data occur as a contiguous block
    at the indicated position. -/
theorem replace_affine (E : Bits × Bits × Bits → Bits) (i j : Nat) (x : Bits)
    (hi : i < x.length) (hj : j < x.length) (m : Nat) :
    ∃ u v : Bits, ∀ y : Bits, y.length = m → replace E i j y x = u ++ y ++ v :=
  grid_affine (field E x) i j x.length x.length m hi hj

/-- Each field contributes at least its delimiter bit. -/
theorem product_length_lower (E : Bits × Bits × Bits → Bits) (x : Bits) :
    x.length * x.length ≤ (product E x).length := by
  have hr (f : Nat → Bits) (s : Bits) (n : Nat) :
      n + s.length ≤ (row f s n).length := by
    induction n with
    | zero => simp [row]
    | succ n ih => rw [row, joinB_length]; omega
  have hg (f : Nat → Nat → Bits) (m n : Nat) : m*n ≤ (grid f n m).length := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [grid, Nat.succ_mul]
      have := hr (f m) (grid f n m) n
      omega
  exact hg (field E x) x.length x.length

end OWF.Univ
