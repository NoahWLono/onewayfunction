import OWF.Scalar

namespace OWF.IL

/-- The binary inner product, with zero padding on either side. -/
def dot : Bits → Bits → Bool
  | [], _ => false
  | _ :: _, [] => false
  | a :: s, b :: x => (a && b) ^^ dot s x

/-- Rows of the binary matrix are consecutive n-bit segments of the seed. -/
def hash (n : Nat) : Nat → Bits → Bits → Bits
  | 0, _, _ => []
  | k+1, seed, x => dot (seed.take n) x :: hash n k (seed.drop n) x

@[simp] theorem hash_length (n k : Nat) (seed x : Bits) : (hash n k seed x).length = k := by
  induction k generalizing seed <;> simp [hash, *]

private theorem bit_split (n : Nat) (f : Bits → Nat) :
    W (n+1) f = W n (fun s => f (false :: s) + f (true :: s)) := by
  have app (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs <;> simp [*, Nat.add_assoc]
  simp only [W, words, List.map_append, List.map_map, Function.comp_def, app, sum_map_add]

private theorem scale (n a : Nat) (f : Bits → Nat) :
    W n (fun h => a * f h) = a * W n f := by
  unfold W
  induction words n <;> simp [*, Nat.mul_add]

private theorem congrW (n : Nat) {f g : Bits → Nat}
    (h : ∀ s : Bits, s.length = n → f s = g s) : W n f = W n g :=
  congrArg List.sum (List.map_congr_left (fun s hs => h s (mem_words.mp hs)))

private theorem dot_collision {n : Nat} {x z : Bits}
    (hx : x.length = n) (hz : z.length = n) (hne : x ≠ z) :
    2 * W n (fun h => if dot h x = dot h z then 1 else 0) = 2^n := by
  induction n generalizing x z with
  | zero => simp_all
  | succ n ih =>
    cases x with
    | nil => contradiction
    | cons a x =>
      cases z with
      | nil => contradiction
      | cons b z =>
        rw [bit_split, Nat.pow_succ]
        by_cases hab : a = b
        · subst b
          have h := ih (x := x) (z := z) (by simpa using hx) (by simpa using hz)
            (by simpa using hne)
          have e (s : Bits) : dot (true :: s) (a :: x) = dot (true :: s) (a :: z) ↔
              dot s x = dot s z := by cases a <;> simp [dot]
          simp only [e, show ∀ s y : Bits, dot (false :: s) (a :: y) = dot s y by
            intros; simp [dot]]
          unfold W at *
          rw [sum_map_add]
          omega
        · have eq (s : Bits) :
              (if dot (false :: s) (a :: x) = dot (false :: s) (b :: z) then 1 else 0) +
              (if dot (true :: s) (a :: x) = dot (true :: s) (b :: z) then 1 else 0) = 1 := by
            cases a <;> cases b <;> try contradiction
            all_goals cases hx' : dot s x <;> cases hz' : dot s z <;>
              simp only [dot, hx', hz'] <;> decide
          simp only [eq, W_const]
          omega

private theorem split_hash (n k : Nat) (x z : Bits) :
    W (n*(k+1)) (fun h => if hash n (k+1) h x = hash n (k+1) h z then 1 else 0) =
      W (n*k) (fun h => if hash n k h x = hash n k h z then 1 else 0) *
      W n (fun h => if dot h x = dot h z then 1 else 0) := by
  rw [Nat.mul_succ, Nat.add_comm, W_split, ← scale]
  apply congrW
  intro s hs
  have ht (t : Bits) : (s ++ t).take n = s := by rw [← hs, List.take_left]
  have hd (t : Bits) : (s ++ t).drop n = t := by rw [← hs, List.drop_left]
  simp only [hash, ht, hd, List.cons.injEq]
  by_cases he : dot s x = dot s z <;> simp [he, W_const]

theorem hash_collision_exact {n : Nat} (k : Nat) {x z : Bits}
    (hx : x.length = n) (hz : z.length = n) (hne : x ≠ z) :
    2^k * W (n*k) (fun h => if hash n k h x = hash n k h z then 1 else 0) = 2^(n*k) := by
  induction k with
  | zero => simp [hash, W_const]
  | succ k ih =>
    rw [split_hash, Nat.pow_succ, Nat.mul_mul_mul_comm, ih, dot_collision hx hz hne,
      Nat.mul_succ, Nat.pow_add]

theorem hash_collision {n : Nat} (k : Nat) {x z : Bits}
    (hx : x.length = n) (hz : z.length = n) (hne : x ≠ z) :
    2^k * W (n*k) (fun h => if hash n k h x = hash n k h z then 1 else 0) ≤ 2^(n*k) :=
  Nat.le_of_eq (hash_collision_exact k hx hz hne)

private def bitAt (s : Bits) (i : Nat) := decide ((s.drop i).take 1 = [true])

private theorem dot_nil (s : Bits) : dot s [] = false := by cases s <;> rfl

private theorem dot_snoc (s x : Bits) (a : Bool) :
    dot (s ++ [a]) x = (dot s x ^^ (a && bitAt x s.length)) := by
  induction s generalizing x with
  | nil =>
    cases x with
    | nil => cases a <;> rfl
    | cons b x => cases a <;> cases b <;> rfl
  | cons c s ih =>
    cases x with
    | nil => simp [dot_nil,bitAt]
    | cons b x =>
      simp only [List.cons_append, dot, ih, Bool.xor_assoc, List.length_cons, bitAt,
        List.drop_succ_cons]

private theorem dot_step (s x : Bits) (i : Nat) (hi : i < s.length) :
    dot (s.take (i+1)) x =
      (dot (s.take i) x ^^ (bitAt s i && bitAt x i)) := by
  have hd : (s.drop i).take 1 = [bitAt s i] := by
    rw [bitAt, List.drop_eq_getElem_cons hi]
    cases s[i] <;> rfl
  rw [List.take_add, hd, dot_snoc, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]

private theorem poly_xor {X : Type} [Represent X] {p q : X → Bool} (hp : Poly p) (hq : Poly q) :
    Poly (fun x => p x ^^ q x) := by
  have h := Poly.branch hp (Poly.branch hq (Poly.flag false) (Poly.flag true)) hq
  have he : (fun x => if p x then (if q x then false else true) else q x) =
      (fun x => p x ^^ q x) := by
    funext x
    cases p x <;> cases q x <;> rfl
  exact he ▸ h

private theorem poly_bitAt {X : Type} [Represent X] {f g : X → Bits}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => bitAt (f x) (g x).length) :=
  Poly.eqB.comp ((Poly.take.comp ((Poly.const [true]).pair
    (Poly.drop.comp (hg.pair hf)))).pair (Poly.const [true]))

private def dotStep (p : (Bits × Bits) × Bits × Bits) : Bits :=
  let i := p.2.1.length
  [decide (p.2.2 = [true]) ^^ (bitAt p.1.1 i && bitAt p.1.2 i)]

private theorem poly_single {X : Type} [Represent X] {f : X → Bool} (hf : Poly f) :
    Poly (fun x => [f x]) := by
  have he (b : Bool) : (if b then [true] else [false]) = [b] := by cases b <;> rfl
  simpa only [he] using Poly.branch hf (Poly.const [true]) (Poly.const [false])

private theorem poly_dotStep : Poly dotStep :=
  poly_single (poly_xor (Poly.eqB.comp ((Poly.snd.comp Poly.snd).pair (Poly.const [true])))
    ((poly_bitAt (Poly.fst.comp Poly.fst) (Poly.fst.comp Poly.snd)).conj
      (poly_bitAt (Poly.snd.comp Poly.fst) (Poly.fst.comp Poly.snd))))

private theorem dot_iter (p : Bits × Bits) (i : Nat) (hi : i ≤ p.1.length) :
    indexed dotStep p [false] i = [dot (p.1.take i) p.2] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he (b : Bool) : decide ([b] = [true]) = b := by cases b <;> rfl
    simp only [indexed,dotStep,unary_length,ih (by omega),he,dot_step p.1 p.2 i hi]

theorem poly_dot : Poly (fun p : Bits × Bits => dot p.1 p.2) := by
  have h := poly_indexed (UPoly.len Poly.fst) (Poly.const [false]) (UPoly.const 1)
    poly_dotStep (fun p i hi => by rw [dot_iter p i hi]; exact Nat.le_refl _)
  have he (b : Bool) : decide ([b] = [true]) = b := by cases b <;> rfl
  simpa only [dot_iter _ _ (Nat.le_refl _),List.take_length,he] using
    Poly.eqB.comp (h.pair (Poly.const [true]))

private theorem hash_snoc (n k : Nat) (seed x : Bits) :
    hash n (k+1) seed x = hash n k seed x ++ [dot ((seed.drop (n*k)).take n) x] := by
  induction k generalizing seed with
  | zero => simp [hash]
  | succ k ih =>
    rw [hash, ih, hash]
    simp only [List.cons_append, List.drop_drop, Nat.mul_succ, Nat.add_comm n]

private abbrev Input := Bits × Bits × Bits × Bits

private def hashStep (p : Input × Bits × Bits) : Bits :=
  let n := p.1.1.length
  let row := (p.1.2.2.1.drop (n*p.2.1.length)).take n
  p.2.2 ++ [dot row p.1.2.2.2]

private theorem poly_hashStep : Poly hashStep := by
  have hn : Poly (fun p : Input × Bits × Bits => p.1.1) := Poly.fst.comp Poly.fst
  have hi : Poly (fun p : Input × Bits × Bits => p.2.1) := Poly.fst.comp Poly.snd
  have hp : Poly (fun p : Input × Bits × Bits => p.1.2.2) :=
    Poly.snd.comp (Poly.snd.comp Poly.fst)
  have hd := Poly.drop.comp
    (Poly.pair ((UPoly.len hn).mul (UPoly.len hi)) (Poly.fst.comp hp))
  simp only [unary_length] at hd
  have hr := Poly.take.comp (hn.pair hd)
  exact Poly.append.comp ((Poly.snd.comp Poly.snd).pair
    (poly_single (poly_dot.comp (hr.pair (Poly.snd.comp hp)))))

private theorem hash_iter (p : Input) (k : Nat) :
    indexed hashStep p [] k = hash p.1.length k p.2.2.1 p.2.2.2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [indexed, hash_snoc, ih]; simp only [hashStep, unary_length]

theorem poly_hash :
    Poly (fun p : Bits × Bits × Bits × Bits =>
      hash p.1.length p.2.1.length p.2.2.1 p.2.2.2) := by
  have hk : UPoly (fun p : Input => p.2.1.length) := UPoly.len (Poly.fst.comp Poly.snd)
  have h := poly_indexed hk (Poly.const []) hk poly_hashStep
    (fun p i hi => by rw [hash_iter,hash_length]; exact hi)
  simpa only [hash_iter] using h

end OWF.IL
