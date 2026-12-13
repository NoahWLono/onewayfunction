import OWF.DecisionVariance
import OWF.DecisionProgram

namespace OWF.DecisionGame
open BitGame

private def imitation (g : Bits → Bits) (n b : Nat)
    (A : Bits → Bits → Bool) (L : Bits → Bool) :=
  W n (fun x => W b (fun r => if L (g x) = A (g x) r then 1 else 0))

private theorem imitate {g : Bits → Bits} {label : Bits → Bool}
    {n b D : Nat} {A : Bits → Bits → Bool} (h : close g label n b A D) (L : Bits → Bool) :
    D * (score g label n L * 2^b) ≤ D * imitation g n b A L + 2^n * 2^b ∧
    D * imitation g n b A L ≤ D * (score g label n L * 2^b) + 2^n * 2^b := by
  let P := fun y z => decide (L y = z)
  constructor
  · simpa only [actual,pretend,P,score,imitation,decide_eq_true_eq] using h P
  · let Q := fun y z => !P y z
    have hr : score g label n L + actual g label n Q = 2^n := by
      unfold score actual W
      rw [← sum_map_add]
      have he (x : Bits) : (if L (g x) = label x then 1 else 0) +
          (if Q (g x) (label x) then 1 else 0) = 1 := by
        simp [Q,P]; split <;> simp_all
      simp only [he,List.map_const',List.sum_replicate_nat,words_length,Nat.mul_one]
    have hi : imitation g n b A L + pretend g n b A Q = 2^n * 2^b := by
      unfold imitation pretend W
      rw [← sum_map_add]
      have he (x : Bits) (r : Bits) : (if L (g x) = A (g x) r then 1 else 0) +
          (if Q (g x) (A (g x) r) then 1 else 0) = 1 := by
        by_cases hh : L (g x) = A (g x) r <;> simp [Q,P,hh]
      simp only [← sum_map_add,he,List.map_const',List.sum_replicate_nat,words_length,
        Nat.mul_one]
    have hr' := congrArg (fun z => D * (z*2^b)) hr
    have hi' := congrArg (fun z => D*z) hi
    simp only [Nat.add_mul,Nat.mul_add] at hr' hi'
    have := h Q
    omega

private theorem scale (n c : Nat) (f : Bits → Nat) :
    c * W n f = W n (fun x => c * f x) := by
  unfold W
  induction words n <;> simp [*,Nat.mul_add]

private theorem scaleR (n c : Nat) (f : Bits → Nat) :
    W n f * c = W n (fun x => f x * c) := by
  unfold W
  induction words n <;> simp [*,Nat.add_mul]

private theorem aggregate (n a b c d : Nat) (f g : Bits → Nat)
    (h : ∀ x : Bits, a * (f x*b) ≤ c*g x + d) :
    a * (W n f * b) ≤ c * W n g + 2^n * d := by
  rw [scaleR, scale, scale n c, ← W_const]
  unfold W
  rw [← sum_map_add]
  exact sum_map_mono _ (fun x _ => h x)

private theorem combine {D T s i j v X R S : Nat}
    (hD : 3*T ≤ D) (ht : 0 < D) (hR : 0 < R)
    (h1 : D*(s*R) ≤ D*i + X*R)
    (h2 : D*(i*S) ≤ D*j + X*(R*S))
    (h3 : D*j ≤ D*(v*R) + S*(X*R)) :
    T*(s*S) ≤ T*v + X*S := by
  have hi := Nat.mul_le_mul_right S h1
  rw [Nat.add_mul,Nat.mul_assoc D i,Nat.mul_assoc X R,Nat.mul_assoc D (s*R),
    Nat.mul_right_comm s R] at hi
  rw [Nat.mul_left_comm S, Nat.mul_comm S R] at h3
  have hb : D*(s*S) ≤ D*v + 3*(X*S) := by
    apply Nat.le_of_mul_le_mul_right _ hR
    rw [Nat.add_mul,Nat.mul_assoc D (s*S), Nat.mul_assoc D v, Nat.mul_assoc 3,
      Nat.mul_assoc X S, Nat.mul_comm S R]
    omega
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [Nat.mul_add,Nat.mul_left_comm D T,Nat.mul_left_comm D T]
  apply Nat.le_trans (Nat.mul_le_mul_left T hb)
  rw [Nat.mul_add, ← Nat.mul_assoc T 3,Nat.mul_comm T 3]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hD) _

private theorem aggregate_flip (n a b c d : Nat) (f g : Bits → Nat)
    (h : ∀ x : Bits, a * f x ≤ c*(g x*b) + d) :
    a * W n f ≤ c * (W n g*b) + 2^n * d := by
  rw [scaleR, scale, scale n c, ← W_const]
  unfold W
  rw [← sum_map_add]
  exact sum_map_mono _ (fun x _ => h x)

private theorem from_bit {g : Bits → Bits} {label : Bits → Bool}
    {n b t D T : Nat} {A : Bits → Bits → Bool} (h : close g label n b A D)
    (hD : 3*T ≤ D) (hd : 0 < D)
    (hmajor : ∀ (F : Bits → Bool) (L : Bool),
      D * (W b (fun r => if L = F r then 1 else 0) * 2^(b*t)) ≤
      D * W b (fun r => W (b*t) (fun s => if majority F b t s = F r then 1 else 0)) +
      2^b * 2^(b*t)) :
    competitive g label n (b*t) (fun y => majority (A y) b t) T := by
  intro L
  let C := fun y => majority (A y) b t
  let G := fun s y => C y s
  let E := fun x r s => if C (g x) s = A (g x) r then 1 else 0
  have h2 : D * (imitation g n b A L * 2^(b*t)) ≤
      D * W n (fun x => W b (fun r => W (b*t) (E x r))) + 2^n * (2^b * 2^(b*t)) :=
    aggregate _ _ _ _ _ _ _ (fun x => hmajor (A (g x)) (L (g x)))
  have h3 := aggregate_flip (b*t) D (2^b) D (2^n * 2^b)
    (fun s => imitation g n b A (G s)) (fun s => score g label n (G s))
    (fun s => (imitate h (G s)).2)
  have hmix : W n (fun x => W b (fun r => W (b*t) (E x r))) =
      W (b*t) (fun s => imitation g n b A (G s)) := by
    unfold imitation
    rw [W_swap (b*t) n]
    unfold W
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    exact W_swap b (b*t) (E x)
  rw [hmix] at h2
  unfold score at h3
  rw [W_swap (b*t) n (fun s x => if G s (g x) = label x then 1 else 0)] at h3
  exact combine hD hd (Nat.pow_pos (by decide)) (imitate h L).1 h2 h3

private theorem expand {g : Bits → Bits} {label : Bits → Bool}
    {n b c T : Nat} {A : Bits → Bits → Bool} (h : competitive g label n b A T)
    (hbc : b ≤ c) :
    competitive g label n c (fun y r => A y (r.take b)) T := by
  intro L
  have hpad : played g label n c (fun y r => A y (r.take b)) =
      2^(c-b) * played g label n b A := by
    rw [played,played,scale]
    unfold W
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    have he := W_prefix b (c-b) (fun r => if A (g x) r = label x then 1 else 0)
    rw [Nat.add_sub_of_le hbc] at he
    exact he
  rw [hpad,show 2^c = 2^(c-b)*2^b by rw [← Nat.pow_add,Nat.sub_add_cancel hbc],
    Nat.mul_left_comm (score _ _ _ _), Nat.mul_left_comm T,
    Nat.mul_left_comm T (2^(c-b)) (played _ _ _ _ _),Nat.mul_left_comm (2^n)]
  simpa only [Nat.mul_add] using Nat.mul_le_mul_left (2^(c-b)) (h L)

/-- In the absence of one-way functions, a single efficient randomized
    rule competes with every decision rule on all lengths of arbitrarily
    late polynomial intervals. It sees only the public view and fresh coins. -/
theorem competitive_bands {g : Bits → Bits} {label : Bits → Bool}
    (hg : Poly g) (hl : Poly label) (h : ¬ExistsOWF) (d q : Nat) (hq : 1 ≤ q) :
    ∃ B : Test, Poly B ∧ ∃ l : Nat, ∀ M, ∃ m : Nat, M ≤ m ∧
      ∀ n : Nat, m ≤ n → n ≤ m^q →
        competitive g label n (coins l n) (fun y r => B (unary n,y,r)) (n^d) := by
  obtain ⟨A,ha,k,hk⟩ := close_bands hg hl h (d+2) q hq
  let e := (d+2)*2+2
  obtain ⟨B,hb,l,hB⟩ := poly_majority ha k e
  refine ⟨B,hb,l,fun M => ?_⟩
  obtain ⟨m,hm,hs⟩ := hk (max 3 M)
  refine ⟨m,by omega,fun n hn ht => ?_⟩
  have hD : 3*n^d ≤ n^(d+2) := by
    rw [Nat.pow_add,Nat.mul_comm 3]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (by omega) (Nat.le_pow (by decide)))
  have hsize : 4*(n^(d+2))^2 ≤ (n+2)^e := by
    unfold e
    rw [← Nat.pow_mul, Nat.pow_add (n+2) ((d+2)*2), Nat.mul_comm 4]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 2)
  have hmajor (F : Bits → Bool) (L : Bool) :=
    majority_bound F (coins k n) ((n+2)^e) (n^(d+2)) L hsize
  have hlearn := from_bit (hs n hn ht) hD (Nat.pow_pos (by omega)) hmajor
  have hex := expand hlearn (hB n).1
  simp only [(hB n).2]
  exact hex

theorem hard_implies {g : Bits → Bits} {label : Bits → Bool} {d : Nat}
    (hg : Poly g) (hl : Poly label) (hh : Hard g label d) : ExistsOWF := by
  apply Classical.byContradiction
  intro h
  obtain ⟨B,hb,l,hL⟩ := competitive_bands hg hl h d 1 (by decide)
  obtain ⟨N,hN⟩ := hh B hb l
  obtain ⟨m,hm,hc⟩ := hL N
  exact hN m hm (hc m (Nat.le_refl _) (by simp))

end OWF.DecisionGame
