import OWF.IPOrthogonal

namespace OWF.IP
open IL

/-- Unnormalized correlation with the sign of binary inner product. -/
def corr (n : Nat) (F : Bits → Bits → Int) : Int :=
  ((words n).map (fun x => ((words n).map (fun y => F x y * χ (dot x y))).sum)).sum

private def S (n : Nat) (f : Bits → Int) : Int := ((words n).map f).sum

private theorem s_congr {n : Nat} {f g : Bits → Int}
    (h : ∀ x : Bits, x.length = n → f x = g x) : S n f = S n g :=
  congrArg List.sum (List.map_congr_left (fun x hx => h x (mem_words.mp hx)))

private theorem s_le {n : Nat} {f g : Bits → Int}
    (h : ∀ x, f x ≤ g x) : S n f ≤ S n g := by
  unfold S
  induction words n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Int.add_le_add (h x) ih

private theorem s_add (n : Nat) (f g : Bits → Int) :
    S n (fun x => f x + g x) = S n f + S n g := by
  unfold S
  induction words n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem s_left (n : Nat) (a : Int) (f : Bits → Int) :
    S n (fun x => a * f x) = a * S n f := by
  unfold S
  induction words n <;> simp [*,Int.mul_add]

private theorem s_right (n : Nat) (a : Int) (f : Bits → Int) :
    S n (fun x => f x * a) = S n f * a := by
  unfold S
  induction words n <;> simp [*,Int.add_mul]

private theorem s_const (n : Nat) (a : Int) : S n (fun _ => a) = (2:Int)^n * a := by
  have h (xs : List Bits) : (xs.map (fun _ => a)).sum = (xs.length : Int) * a := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Int.add_mul,Int.add_comm]
  simp only [S,h,words_length,Int.natCast_pow]
  rfl

private theorem s_swap (n : Nat) (f : Bits → Bits → Int) :
    S n (fun x => S n (f x)) = S n (fun y => S n (fun x => f x y)) := by
  have he (xs : List Bits) : (xs.map (fun x => S n (f x))).sum =
      S n (fun y => (xs.map (fun x => f x y)).sum) := by
    induction xs with
    | nil => simp [s_const]
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,s_add]
  exact he _

private theorem diagonal (n : Nat) (x : Bits) (hx : x.length = n) (f : Bits → Int) :
    S n (fun z => if x = z then f z else 0) = f x := by
  have h (xs : List Bits) (hd : xs.Nodup) :
      (xs.map (fun z => if x = z then f z else 0)).sum =
        if x ∈ xs then f x else 0 := by
    induction xs with
    | nil => simp
    | cons z zs ih =>
      obtain ⟨hz,hdz⟩ := List.nodup_cons.mp hd
      by_cases he : x = z
      · subst z
        simp [ih hdz,hz]
      · simp [ih hdz,he]
  rw [S,h _ (words_nodup n),if_pos (mem_words.mpr hx)]

private def had (n : Nat) (a : Bits → Int) (y : Bits) :=
  S n (fun x => a x * χ (dot x y))

private theorem inverse (n : Nat) (a : Bits → Int) {x : Bits} (hx : x.length = n) :
    S n (fun y => χ (dot x y) * had n a y) = a x * (2:Int)^n := by
  have expand (y : Bits) : χ (dot x y) * had n a y =
      S n (fun z => χ (dot x y) * (a z * χ (dot z y))) :=
    (s_left _ _ _).symm
  simp only [expand]
  rw [s_swap n (fun y z => χ (dot x y) * (a z * χ (dot z y)))]
  apply Eq.trans _ (diagonal n x hx (fun z => a z * (2:Int)^n))
  apply s_congr
  intro z hz
  simp only [Int.mul_left_comm _ (a z), s_left]
  have ho : S n (fun y => χ (dot x y) * χ (dot z y)) =
      if x = z then (2:Int)^n else 0 := orthogonal n x z hx hz
  rw [ho]
  split <;> simp

private theorem energy (n : Nat) (a : Bits → Int) :
    S n (fun y => had n a y * had n a y) = S n (fun x => a x * a x) * (2:Int)^n := by
  have expand (y : Bits) : had n a y * had n a y =
      S n (fun x => a x * χ (dot x y) * had n a y) :=
    (s_right _ _ _).symm
  simp only [expand]
  rw [s_swap n (fun y x => a x * χ (dot x y) * had n a y),← s_right]
  apply s_congr
  intro x hx
  simp only [Int.mul_assoc, s_left, inverse n a hx]

private theorem corr_as_sum (n : Nat) (a b : Bits → Int) :
    corr n (fun x y => a x * b y) = S n (fun y => had n a y * b y) := by
  change S n (fun x => S n (fun y => a x * b y * χ (dot x y))) = _
  rw [s_swap n (fun x y => a x * b y * χ (dot x y))]
  apply s_congr
  intro y _
  rw [had, ← s_right]
  apply s_congr
  intro x _
  ac_rfl

private theorem scaled_square (r u v : Int) : 2*r*(u*v) ≤ u*u + r*r*(v*v) := by
  have h : 0 ≤ (u-r*v)*(u-r*v) := by
    rcases Int.le_total (u-r*v) 0 with h | h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    · exact Int.mul_nonneg h h
  have he : u*(r*v) = r*(u*v) := by ac_rfl
  have he' : r*v*u = r*(u*v) := by ac_rfl
  have he'' : r*v*(r*v) = r*r*(v*v) := by ac_rfl
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, he, he',he''] at h
  rw [Int.mul_assoc 2]
  omega

private theorem pow_add (n m : Nat) : (2:Int)^(n+m) = (2:Int)^n * (2:Int)^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

private theorem norm_bound (n : Nat) {f : Bits → Int} (h : ∀ x, f x * f x ≤ 1) :
    S n (fun x => f x * f x) ≤ (2:Int)^n := by
  have hh := s_le (n := n) (f := fun x => f x * f x) (g := fun _ => 1) h
  simpa only [s_const,Int.mul_one] using hh

/-- For length 2k, any product of two bounded integer functions has
unnormalized correlation at most 2^(3k) with the Hadamard matrix.
The scaled Cauchy estimate uses r = 2^k, avoiding real square roots. -/
theorem rectangle (k : Nat) (a b : Bits → Int) (ha : ∀ x, a x * a x ≤ 1)
    (hb : ∀ y, b y * b y ≤ 1) :
    corr (2*k) (fun x y => a x * b y) ≤ (2:Int)^(3*k) := by
  let n := 2*k
  let r := (2:Int)^k
  have hr : r*r = (2:Int)^n := by rw [show n = k+k by unfold n; omega, pow_add]
  have hp : 0 < 2*r := Int.mul_pos (by decide) (Int.pow_pos (by decide))
  have hn : 0 ≤ (2:Int)^n := Int.pow_nonneg (by decide)
  have hs : 2*r * corr n (fun x y => a x * b y) ≤
      S n (fun x => a x * a x) * (2:Int)^n + (2:Int)^n * S n (fun y => b y * b y) := by
    rw [corr_as_sum, ← energy, ← hr, ← s_left, ← s_left, ← s_add]
    exact s_le (fun y => scaled_square r (had n a y) (b y))
  apply Int.le_of_mul_le_mul_left _ hp
  refine Int.le_trans hs ?_
  have hc := Int.add_le_add
    (Int.mul_le_mul_of_nonneg_right (norm_bound n ha) hn)
    (Int.mul_le_mul_of_nonneg_left (norm_bound n hb) hn)
  refine Int.le_trans hc ?_
  rw [Int.mul_assoc 2, ← pow_add n n]
  unfold r
  rw [← pow_add, show n+n = k+3*k by unfold n; omega]
  omega

end OWF.IP
