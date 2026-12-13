import OWF.DecisionGame

namespace OWF.DecisionGame

theorem rank_lt (t : Bits) : rank t < 2^t.length := by
  induction t with
  | nil => decide
  | cons b t ih =>
    rw [rank, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem rank_perm (n : Nat) : (words n).map rank = List.range (2^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words, List.map_append, Nat.pow_succ, Nat.mul_two, List.range_add, ← ih]
    congr 1
    · simp [List.map_map, Function.comp_def, rank]
    · rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro x hx
      simp [rank, Function.comp_def, mem_words.mp hx]

theorem rank_count (n : Nat) (t : Bits) (ht : t.length = n) :
    W n (fun z => if rank z < rank t then 1 else 0) = rank t := by
  have h := rank_lt t
  rw [ht] at h
  let p := fun a => decide (a < rank t)
  have hmap : W n (fun z => if rank z < rank t then 1 else 0) =
      (((words n).map rank).filter p).length := by
    rw [← sum_map_indicator]
    simp [W,List.map_map,Function.comp_def,p]
  rw [hmap, rank_perm]
  have hr : List.range (2^n) = List.range (rank t) ++
      (List.range (2^n - rank t)).map (rank t + ·) := by
    rw [← List.range_add,Nat.add_sub_of_le (Nat.le_of_lt h)]
  rw [hr, List.filter_append, List.filter_eq_self.mpr
    (show ∀ a ∈ List.range (rank t), p a = true by simp [p])]
  have he : ((List.range (2^n - rank t)).map (rank t + ·)).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    simp [p]
  rw [he, List.append_nil, List.length_range]

theorem poly_feature {g : Bits → Bits} (hg : Poly g) : Poly (feature g) := by
  have hn := Amp.poly_base 0
  have h := (hg.comp (Poly.take.comp (Poly.pair hn Poly.ident))).joinB
    (Poly.take.comp (Poly.pair hn (Poly.drop.comp (Poly.pair hn Poly.ident))))
  simpa only [unary_length] using h

/-- Read from the least significant end, using zero for a missing bit. -/
private def fromRight (x : Bits) (i : Nat) : Bool :=
  if decide (i < x.length) then bit x (x.length-(i+1)) else false

private def low (x : Bits) (i : Nat) := rank (x.drop (x.length-i))

private theorem low_lt (x : Bits) (i : Nat) : low x i < 2^i := by
  apply Nat.lt_of_lt_of_le (rank_lt _)
  apply Nat.pow_le_pow_right (by decide)
  rw [List.length_drop]
  omega

private theorem low_step (x : Bits) (i : Nat) :
    low x (i+1) = (if fromRight x i then 2^i else 0) + low x i := by
  unfold low fromRight
  by_cases hi : i < x.length
  · have h : x.length-(i+1) < x.length := by omega
    have hs : x.length-(i+1)+1 = x.length-i := by omega
    have hl : (x.drop (x.length-i)).length = i := by rw [List.length_drop]; omega
    rw [List.drop_eq_getElem_cons h, rank, hs, hl]
    simp [hi,bit,List.getElem?_eq_getElem h]
  · simp [hi,show x.length-(i+1) = 0 by omega,show x.length-i = 0 by omega]

private theorem low_end (x : Bits) (i : Nat) (hi : x.length ≤ i) : low x i = rank x := by
  simp [low, Nat.sub_eq_zero_of_le hi]

private def choose (a b u : Bool) : Bool :=
  if a then (if b then u else false) else (if b then true else u)

private theorem choose_correct (x y : Bits) (i : Nat) :
    choose (fromRight x i) (fromRight y i) (decide (low x i ≤ low y i)) =
    decide (low x (i+1) ≤ low y (i+1)) := by
  rw [low_step,low_step y]
  have hx := low_lt x i
  have hy := low_lt y i
  cases fromRight x i <;> cases fromRight y i <;> simp [choose] <;> omega

private theorem poly_fromRight {X : Type} [Represent X] {x t : X → Bits}
    (hx : Poly x) (ht : Poly t) :
    Poly (fun p => fromRight (x p) (t p).length) := by
  have hd := (UPoly.len hx).sub ((UPoly.len ht).add (UPoly.const 1))
  have hb := BitGame.poly_bit.comp (hx.pair hd)
  simp only [unary_length] at hb
  exact Poly.branch ((UPoly.len ht).lt (UPoly.len hx)) hb (Poly.flag false)

private def cmpStep (p : (Bits × Bits) × Bits × Bits) : Bits :=
  let i := p.2.1.length
  [choose (fromRight p.1.1 i) (fromRight p.1.2 i) (bit p.2.2 0)]

private theorem poly_cmpStep : Poly cmpStep := by
  have ht : Poly (fun p : (Bits × Bits) × Bits × Bits => p.2.1) := Poly.fst.comp Poly.snd
  have hx := poly_fromRight (Poly.fst.comp Poly.fst) ht
  have hy := poly_fromRight (Poly.snd.comp Poly.fst) ht
  have hu : Poly (fun p : (Bits × Bits) × Bits × Bits => bit p.2.2 0) :=
    BitGame.poly_bit.comp ((Poly.snd.comp Poly.snd).pair (Poly.const []))
  have hc := Poly.branch hx (Poly.branch hy hu (Poly.flag false)) (Poly.branch hy (Poly.flag true) hu)
  have he (b : Bool) : (if b then [true] else [false]) = [b] := by cases b <;> rfl
  simpa only [he] using Poly.branch hc (Poly.const [true]) (Poly.const [false])

private theorem cmp_correct (p : Bits × Bits) (i : Nat) :
    indexed cmpStep p [true] i = [decide (low p.1 i ≤ low p.2 i)] := by
  induction i with
  | zero => simp [indexed,low,rank]
  | succ i ih =>
    have h (b : Bool) : bit [b] 0 = b := by rfl
    simp only [indexed,cmpStep,ih,unary_length,h,choose_correct]

/-- Compare arbitrary binary words, including unequal lengths. A more
    significant mismatch overrides the answer for all lower positions. -/
theorem poly_rank_le : Poly (fun p : Bits × Bits => decide (rank p.1 ≤ rank p.2)) := by
  have hn : UPoly (fun p : Bits × Bits => p.1.length + p.2.length) :=
    (UPoly.len Poly.fst).add (UPoly.len Poly.snd)
  have h := poly_indexed hn (Poly.const [true]) (UPoly.const 1) poly_cmpStep
    (fun p i _ => by rw [cmp_correct]; exact Nat.le_refl _)
  have ha := BitGame.poly_bit.comp (h.pair (Poly.const []))
  have he (p : Bits × Bits) :
      bit (indexed cmpStep p [true] (p.1.length+p.2.length)) 0 =
      decide (rank p.1 ≤ rank p.2) := by
    rw [cmp_correct,low_end p.1 _ (by omega),low_end p.2 _ (by omega)]
    rfl
  simpa only [List.length_nil,he] using ha

theorem poly_target {label : Bits → Bool} (hl : Poly label) : Poly (target label) := by
  have hn := Amp.poly_base 0
  have hb := BitGame.poly_bit.comp (Poly.pair Poly.ident ((UPoly.const 3).mul hn))
  have hx := hl.comp (Poly.take.comp (Poly.pair hn Poly.ident))
  have ht := Poly.take.comp (Poly.pair hn (Poly.drop.comp (Poly.pair hn Poly.ident)))
  have hu := Poly.take.comp
    (Poly.pair hn (Poly.drop.comp (Poly.pair ((UPoly.const 2).mul hn) Poly.ident)))
  simpa only [unary_length] using Poly.branch hb hx (poly_rank_le.comp (ht.pair hu))

end OWF.DecisionGame
