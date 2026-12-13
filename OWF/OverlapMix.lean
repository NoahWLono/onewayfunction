import OWF.Overlap
import OWF.Boundary
import OWF.Universal

namespace OWF.IL

/-- Two public tags keep preimages of the two branches disjoint. -/
def mixed (x : Bits) : Bits :=
  if x.head?.getD false then true :: hardMap x else false :: Univ.universal x

/-- The fixed approximation uses only the efficient branch. -/
def fixed (x : Bits) : Bits := false :: Univ.universal x

theorem fixed_poly : Poly fixed :=
  Poly.append.comp ((Poly.const [false]).pair Univ.universal_poly)

theorem mixed_overlap (n : Nat) (hn : 1 ≤ n) :
    2 * Oracle.matchesAt mixed fixed n = 2^n := by
  cases n with
  | zero => omega
  | succ n =>
    have app (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
      induction xs <;> simp [*,Nat.add_assoc]
    simp [Oracle.matchesAt,W,words,List.map_append,app,List.map_map,Function.comp_def,
      mixed,fixed,List.map_const',List.sum_replicate_nat,Nat.pow_succ,Nat.mul_comm]

private def extractHard : Attack := fun p => (mixed p.2.1).drop 1

private theorem extract_agrees (n : Nat) :
    trials 0 (n+1) ≤ 2 * agreement hardMap extractHard 0 (n+1) := by
  let ok := fun x => decide ((mixed x).drop 1 = hardMap x)
  have hc : 2^n ≤ ((words (n+1)).filter ok).length := by
    have he : (((words n).map (true :: ·)).filter ok) = (words n).map (true :: ·) := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      simp [ok,mixed]
    rw [words,List.filter_append,he,List.length_append,List.length_map,words_length]
    omega
  change trials 0 (n+1) ≤ 2 *
    ((words (coins 0 (n+1))).map (fun _ => ((words (n+1)).filter ok).length)).sum
  rw [List.map_const',List.sum_replicate_nat,words_length,trials,Nat.pow_succ,
    Nat.mul_left_comm 2 (2^coins 0 (n+1))]
  apply Nat.mul_le_mul_left
  omega

/-- An efficient evaluator would compute the diagonal involution on
at least half the inputs of every positive length. -/
theorem mixed_not_poly : ¬ Poly mixed := by
  intro hp
  have he : Poly extractHard :=
    Poly.drop.comp ((Poly.const [false]).pair (hp.comp (Poly.fst.comp Poly.snd)))
  obtain ⟨M,hM⟩ := hardMap_unpredictable extractHard he 0 1
  have hh := hM (M+2) (by omega)
  rw [Nat.pow_one] at hh
  have hlo := Nat.le_trans (extract_agrees (M+1)) (Nat.mul_le_mul_right _
    (show 2 ≤ M+2 by omega))
  exact Nat.not_le.mpr hh hlo

private def feed (A : Attack) (v : Bool) : Attack :=
  fun p => A (p.1,v :: p.2.1,p.2.2)

private theorem feed_poly {A : Attack} (ha : Poly A) (v : Bool) : Poly (feed A v) :=
  ha.comp (Poly.fst.pair ((Poly.append.comp ((Poly.const [v]).pair
    (Poly.fst.comp Poly.snd))).pair (Poly.snd.comp Poly.snd)))

private theorem wins_split (A : Attack) (n : Nat) (r x : Bits)
    (h : wins mixed A n r (mixed x) = true) :
    wins hardMap (feed A true) n r (hardMap x) = true ∨
    wins Univ.universal (feed A false) n r (Univ.universal x) = true := by
  let z := A (unary n,mixed x,r)
  have hz : z.length = n ∧ mixed z = mixed x := of_decide_eq_true h
  have hel := hz.2
  unfold mixed at hel
  cases hx : x.head?.getD false with
  | false =>
    right
    have he : Univ.universal z = Univ.universal x := by
      cases hs : z.head?.getD false <;> simp [hs,hx] at hel
      exact hel
    have eq : z = feed A false (unary n,Univ.universal x,r) := by simp [z,feed,mixed,hx]
    apply decide_eq_true
    rw [← eq]
    exact ⟨hz.1,he⟩
  | true =>
    left
    have he : hardMap z = hardMap x := by
      cases hs : z.head?.getD false <;> simp [hs,hx] at hel
      exact hel
    have eq : z = feed A true (unary n,hardMap x,r) := by simp [z,feed,mixed,hx]
    apply decide_eq_true
    rw [← eq]
    exact ⟨hz.1,he⟩

private theorem split_successes (A : Attack) (k n : Nat) :
    successes mixed A k n ≤ successes hardMap (feed A true) k n +
      successes Univ.universal (feed A false) k n := by
  unfold successes
  rw [← sum_map_add]
  apply sum_map_mono
  intro r _
  unfold OWF.hits
  rw [← sum_map_indicator,← sum_map_indicator,← sum_map_indicator,← sum_map_add]
  apply sum_map_mono
  intro x _
  split
  · next h =>
    rcases wins_split A n r x h with hv|hv <;> rw [if_pos hv] <;> omega
  · exact Nat.zero_le _

/-- Successful inversion on the mixture transfers to one of the two
underlying maps at the same input length and tape budget. -/
theorem mixed_secure (h : ExistsOWF) : Secure mixed := by
  intro A ha k d
  obtain ⟨M,hM⟩ := hardMap_secure _ (feed_poly ha true) k (d+1)
  obtain ⟨N,hN⟩ := (Univ.universal_iff.mpr h).2 _ (feed_poly ha false) k (d+1)
  refine ⟨max 2 (max M N),fun n hn => ?_⟩
  have hm := hM n (by omega)
  have hu := hN n (by omega)
  rw [Nat.pow_succ] at hm hu
  have hh := Nat.mul_le_mul_left (n^d*n) (split_successes A k n)
  rw [Nat.mul_add,Nat.mul_right_comm (n^d) n] at hh
  have hl := Nat.mul_le_mul_left (n^d * successes mixed A k n) (show 2 ≤ n by omega)
  omega

/-- Requiring even the secure witness to fail efficiency preserves
the existence question, with a single fixed efficient approximation. -/
theorem inefficient_iff (d q : Nat) (hd : 1 ≤ d) (hq : 1 ≤ q) :
    ExistsOWF ↔ ∃ f : Bits → Bits, Secure f ∧ ¬Poly f ∧ ∃ M, ∀ m : Nat, M ≤ m →
      ∃ n : Nat, m ≤ n ∧ n ≤ m^q ∧ 2^n ≤ n^d * Oracle.matchesAt f fixed n := by
  constructor
  · intro h
    refine ⟨mixed,mixed_secure h,mixed_not_poly,2,fun m hm =>
      ⟨m,Nat.le_refl _,Nat.le_pow hq,?_⟩⟩
    exact Nat.le_trans (Nat.le_of_eq (mixed_overlap m (by omega)).symm)
      (Nat.mul_le_mul_right _ (Nat.le_trans hm (Nat.le_pow hd)))
  · rintro ⟨f,hs,_,hag⟩
    exact of_agreement hs fixed_poly hq hag

/-- Hardness of this particular inefficient map already suffices. -/
theorem mixed_secure_iff : Secure mixed ↔ ExistsOWF := by
  refine ⟨fun hs => (inefficient_iff 1 1 (by decide) (by decide)).mpr
    ⟨mixed,hs,mixed_not_poly,2,fun m hm => ⟨m,Nat.le_refl _,by simp,?_⟩⟩,mixed_secure⟩
  rw [Nat.pow_one]
  exact Nat.le_trans (Nat.le_of_eq (mixed_overlap m (by omega)).symm)
    (Nat.mul_le_mul_right _ hm)

end OWF.IL
