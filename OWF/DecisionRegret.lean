import OWF.DecisionRank

namespace OWF.DecisionGame

open BitGame

private theorem W_ext (n : Nat) {f g : Bits → Nat}
    (h : ∀ x, x.length = n → f x = g x) : W n f = W n g :=
  congrArg List.sum (List.map_congr_left (fun x hx => h x (mem_words.mp hx)))

private theorem W_add (n : Nat) (f g : Bits → Nat) :
    W n (fun x => f x + g x) = W n f + W n g := sum_map_add _ _ _

private theorem W_scale (n a : Nat) (f : Bits → Nat) :
    W n (fun x => a*f x) = a * W n f := by
  unfold W
  induction words n <;> simp [*,Nat.mul_add]

private theorem W_cons (n : Nat) (f : Bits → Nat) :
    W (n+1) f = W n (fun x => f (false :: x) + f (true :: x)) := by
  have app (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs <;> simp [*,Nat.add_assoc]
  simp only [W,words,List.map_append,List.map_map,Function.comp_def,app,sum_map_add]

private theorem sum_swap (xs : List Bits) (n : Nat) (f : Bits → Bits → Nat) :
    (xs.map (fun x => W n (f x))).sum = W n (fun t => (xs.map (fun x => f x t)).sum) :=
  sum_map_comm _ _ f

/-- One bit selects the real label or an independent threshold comparison. -/
private theorem input_fields (g : Bits → Bits) (label : Bits → Bool)
    (n N d : Nat) (hlo : n^2 ≤ N) (hhi : N < (n+1)^2)
    (he : N = n + (n + (n + (d+1))))
    (x t s r : Bits) (c : Bool) (hx : x.length = n) (ht : t.length = n)
    (hs : s.length = n) (hr : r.length = d) :
    let z := x ++ (t ++ (s ++ (c :: r)))
    feature g z = joinB (g x) t ∧
      target label z = if c then label x else decide (rank t ≤ rank s) := by
  let z := x ++ (t ++ (s ++ (c :: r)))
  have hz : z.length = N := by simp only [z,List.length_append,List.length_cons,hx,ht,hs,hr,he]
  have hbase : Amp.base 0 z.length = n := by rw [hz]; exact Amp.base_eq 0 n N hlo hhi
  have hxt : z.take n = x := by unfold z; rw [← hx,List.take_left]
  have hxd : z.drop n = t ++ (s ++ (c :: r)) := by unfold z; rw [← hx,List.drop_left]
  have htd : z.drop (2*n) = s ++ (c :: r) := by
    rw [Nat.two_mul,← List.drop_drop,hxd,← ht,List.drop_left]
  have hcd : z.drop (3*n) = c :: r := by
    rw [show 3*n = 2*n+n by omega,← List.drop_drop,htd,← hs,List.drop_left]
  have hbit : bit z (3*n) = c := by
    rw [bit,← List.head?_drop,hcd]; rfl
  have htt : (z.drop n).take n = t := by rw [hxd,← ht,List.take_left]
  have hst : (z.drop (2*n)).take n = s := by rw [htd,← hs,List.take_left]
  change feature g z = _ ∧ target label z = _
  simp only [feature,target,hbase,hxt,htt,hst,hbit,and_self]

private theorem threshold_pay (n : Nat) (t : Bits) (v : Bool) (ht : t.length = n) :
    W n (fun s => if v = decide (rank t ≤ rank s) then 1 else 0) =
      if v then 2^n - rank t else rank t := by
  cases v with
  | false => simpa using rank_count n t ht
  | true =>
    have h : W n (fun s => if true = decide (rank t ≤ rank s) then 1 else 0) +
        W n (fun s => if rank s < rank t then 1 else 0) = 2^n := by
      rw [← W_add]
      apply Eq.trans _ (show W n (fun _ => 1) = 2^n by simp [W_const])
      apply W_ext
      intro s _
      by_cases h : rank t ≤ rank s
      · simp [h,Nat.not_lt.mpr h]
      · simp [h,Nat.lt_of_not_ge h]
    rw [rank_count n t ht] at h
    simp only [↓reduceIte]; omega

def unitPay (a j : Nat) (u v : Bool) :=
  (if v then a-j else j) + (if v = u then a else 0)

/-- Sum out the independent word s, the selector bit, and all padding. -/
theorem branch_score (g : Bits → Bits) (label L : Bits → Bool)
    (n N d : Nat) (hlo : n^2 ≤ N) (hhi : N < (n+1)^2)
    (he : N = n + (n + (n + (d+1))))
    (x t : Bits) (hx : x.length = n) (ht : t.length = n) :
    W n (fun s => W (d+1) (fun q =>
      let z := x ++ (t ++ (s ++ q))
      if L (feature g z) = target label z then 1 else 0)) =
      2^d * unitPay (2^n) (rank t) (label x) (L (joinB (g x) t)) := by
  let v := L (joinB (g x) t)
  let P := fun s => if v = decide (rank t ≤ rank s) then 1 else 0
  let a := if v = label x then 1 else 0
  apply Eq.trans (b := W n (fun s => 2^d * (P s + a)))
  · apply W_ext
    intro s hs
    rw [W_cons, ← W_const]
    apply W_ext
    intro r hr
    have hf := input_fields g label n N d hlo hhi he x t s r false hx ht hs hr
    have hu := input_fields g label n N d hlo hhi he x t s r true hx ht hs hr
    simp only [hf.1,hf.2,hu.1,hu.2,Bool.false_eq_true,↓reduceIte]
    rfl
  rw [W_scale,W_add,W_const]
  unfold P
  rw [threshold_pay n t v ht]
  change _ = 2^d * unitPay (2^n) (rank t) (label x) v
  by_cases h : v = label x <;> simp [unitPay,a,h]

private def pay (s u a j : Nat) (v : Bool) :=
  s * (if v then a-j else j) + (if v then u else s-u) * a

private theorem fiber_pay (xs : List Bits) (a j : Nat) (label : Bits → Bool) (v : Bool) :
    (xs.map (fun x => unitPay a j (label x) v)).sum =
      pay xs.length (IL.count xs label) a j v := by
  induction xs with
  | nil => simp [IL.count,pay]
  | cons x xs ih =>
    have hle := List.length_filter_le label xs
    rw [List.map_cons,List.sum_cons,ih]
    cases hx : label x <;> cases v <;>
      simp only [unitPay,pay,IL.count,List.filter_cons,hx,Bool.false_eq_true,
        Bool.true_eq_false,↓reduceIte,List.length_cons,Nat.succ_sub_succ,Nat.succ_sub hle,
        Nat.succ_mul] <;> omega

private def game (g : Bits → Bits) (label : Bits → Bool) (n : Nat) (L : Bits → Bool) :=
  ((support g n).map (fun y =>
    let xs := IL.fiber g n y
    W n (fun t => pay xs.length (IL.count xs label) (2^n) (rank t) (L (joinB y t))))).sum

private theorem score_game (g : Bits → Bits) (label L : Bits → Bool)
    (n N d : Nat) (hlo : n^2 ≤ N) (hhi : N < (n+1)^2)
    (he : N = n + (n + (n + (d+1)))) :
    score (feature g) (target label) N L = 2^d * game g label n L := by
  let f := fun x t => unitPay (2^n) (rank t) (label x) (L (joinB (g x) t))
  apply Eq.trans (b := W n (fun x => W n (fun t => 2^d * f x t)))
  · rw [score,he,W_split]
    apply W_ext
    intro x hx
    rw [W_split]
    apply W_ext
    intro t ht
    rw [W_split]
    exact branch_score g label L n N d hlo hhi he x t hx ht
  simp only [W_scale]
  rw [by_fiber g]
  apply congrArg (fun a => 2^d * a)
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  unfold IL.total
  rw [sum_swap]
  apply W_ext
  intro t _
  rw [← fiber_pay]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have h : g x = y := of_decide_eq_true (List.mem_filter.mp hx).2
  simp only [f,h]

private def rule (g : Bits → Bits) (label : Bits → Bool) (n : Nat) (z : Bits) :=
  let xs := IL.fiber g n (fstB z)
  decide (rank (sndB z) * xs.length ≤ IL.count xs label * 2^n)

private theorem pay_opt (s u a j : Nat) (hu : u ≤ s) (hj : j ≤ a) (v : Bool) :
    pay s u a j (decide (j*s ≤ u*a)) = pay s u a j v + 2 * wrong s u a j v := by
  have h₁ := Nat.mul_le_mul_right a hu
  have h₂ := Nat.mul_le_mul_left s hj
  rw [Nat.mul_comm s j] at h₂
  by_cases h : j*s ≤ u*a <;> cases v <;>
    simp only [pay,wrong,h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
      Nat.mul_sub,Nat.sub_mul,Nat.mul_comm s j] <;> omega

private def charge (g : Bits → Bits) (label : Bits → Bool) (n : Nat) (L : Bits → Bool) :=
  ((support g n).map (fun y =>
    let xs := IL.fiber g n y
    W n (fun t => wrong xs.length (IL.count xs label) (2^n) (rank t) (L (joinB y t))))).sum

private theorem scale_sum (xs : List Bits) (a : Nat) (f : Bits → Nat) :
    a * (xs.map f).sum = (xs.map (fun x => a * f x)).sum := by
  induction xs <;> simp [*,Nat.mul_add]

private theorem game_attains (g : Bits → Bits) (label L : Bits → Bool) (n : Nat) :
    game g label n (rule g label n) = game g label n L + 2 * charge g label n L := by
  unfold game charge
  rw [scale_sum, ← sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  simp only [← W_scale,← W_add,rule,fstB_joinB,sndB_joinB]
  apply W_ext
  intro t ht
  have h := rank_lt t
  rw [ht] at h
  exact pay_opt _ _ _ _ (List.length_filter_le _ _) (Nat.le_of_lt h) _

private theorem regret_charge (g : Bits → Bits) (label : Bits → Bool) (n b : Nat)
    (A : Bits → Bits → Bool) :
    regret g label n b A = W b (fun r => charge g label n (fun z => A z r)) := by
  let e := fun y t r =>
    let xs := IL.fiber g n y
    wrong xs.length (IL.count xs label) (2^n) (rank t) (A (joinB y t) r)
  rw [← show ((support g n).map (fun y => W b (fun r => W n (fun t => e y t r)))).sum =
      W b (fun r => charge g label n (fun z => A z r)) from
    sum_swap (support g n) b (fun y r => W n (fun t => e y t r))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  exact W_swap n b (e y)

/-- The deterministic Bayes rule gains exactly twice the disagreement
weight of the randomized classifier, with a multiplicity for padding. -/
private theorem optimal_score (g : Bits → Bits) (label : Bits → Bool)
    (n N b d : Nat) (A : Bits → Bits → Bool)
    (hlo : n^2 ≤ N) (hhi : N < (n+1)^2) (he : N = n + (n + (n + (d+1)))) :
    score (feature g) (target label) N (rule g label n) * 2^b =
      played (feature g) (target label) N b A + 2^d * (2 * regret g label n b A) := by
  have hp : played (feature g) (target label) N b A =
      W b (fun r => score (feature g) (target label) N (fun y => A y r)) :=
    W_swap N b (fun x r => if A (feature g x) r = target label x then 1 else 0)
  rw [hp,regret_charge,Nat.mul_comm,← W_const,← W_scale,← W_scale,← W_add]
  apply W_ext
  intro r _
  rw [score_game g label _ n N d hlo hhi he,score_game g label _ n N d hlo hhi he,
    game_attains g label (fun z => A z r) n,Nat.mul_add]

/-- A classifier competitive with every deterministic rule is competitive
with the threshold rule. Cancel the common padding and selector factors. -/
theorem regret_sharp (g : Bits → Bits) (label : Bits → Bool) (n N b D : Nat)
    (A : Bits → Bits → Bool) (hn : 4 ≤ n) (hlo : n^2 ≤ N) (hhi : N < (n+1)^2)
    (hc : competitive (feature g) (target label) N b A D) :
    D * regret g label n b A ≤ 2^n * 2^n * 2^n * 2^b := by
  let d := N - (3*n+1)
  have he : N = n + (n + (n + (d+1))) := by
    rw [Nat.pow_two] at hlo
    have := Nat.mul_le_mul_left n hn
    unfold d
    omega
  have h := hc (rule g label n)
  rw [optimal_score g label n N b d A hlo hhi he,Nat.mul_add] at h
  have h' := Nat.le_of_add_le_add_left h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d*2 from Nat.mul_pos
    (Nat.pow_pos (by decide)) (by decide))
  rw [show 2^d*2 * (D * regret g label n b A) = D * (2^d * (2 * regret g label n b A))
    by ac_rfl,show 2^d*2 * (2^n * 2^n * 2^n * 2^b) = 2^N * 2^b by
    rw [he,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_succ]; ac_rfl]
  exact h'

theorem regret_bound (g : Bits → Bits) (label : Bits → Bool) (n N b D : Nat)
    (A : Bits → Bits → Bool) (hn : 4 ≤ n) (hlo : n^2 ≤ N) (hhi : N < (n+1)^2)
    (hc : competitive (feature g) (target label) N b A D) :
    D * regret g label n b A ≤ 2 * 2^n * 2^n * 2^n * 2^b := by
  apply Nat.le_trans (regret_sharp g label n N b D A hn hlo hhi hc)
  simp only [Nat.mul_assoc]
  omega

end OWF.DecisionGame
