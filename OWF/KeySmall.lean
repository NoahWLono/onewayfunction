import OWF.KeyCriterion

namespace OWF.Keys

/-- Every m-bit string appears among the first 2·2^m codes. -/
theorem small_code (x : Bits) :
    ∃ j : Nat, j + 2 ≤ 2 * 2^x.length ∧ codeAt j = x := by
  induction x with
  | nil => exact ⟨0,by decide,rfl⟩
  | cons b x ih =>
    obtain ⟨j,hj,he⟩ := ih
    rw [List.length_cons, Nat.pow_succ]
    cases b with
    | false => exact ⟨j+j+1,by omega,by rw [(codeAt_pair j).1,he]⟩
    | true => exact ⟨j+j+2,by omega,by rw [(codeAt_pair j).2,he]⟩

private abbrev Input := Bits × Bits × Bits × Bits

private def candidate (n i : Nat) : Bits := (codeAt i ++ unary n).take n

private theorem candidate_length (n i : Nat) : (candidate n i).length = n := by
  simp only [candidate,List.length_take,List.length_append,unary_length]
  omega

private theorem candidate_cover (d n m i : Nat) (x : Bits) (hx : x.length = n)
    (hm : m ≤ n) (hd : 2^m ≤ n^d) :
    ∃ j, j < 2*n^d ∧ row family (key i m) (candidate n j) = row family (key i m) x := by
  have ht : (x.take m).length = m := by rw [List.length_take,hx,Nat.min_eq_left hm]
  obtain ⟨j,hj,hc⟩ := small_code (x.take m)
  rw [ht] at hj
  refine ⟨j, by omega, ?_⟩
  have hp : (candidate n j).take m = x.take m := by
    rw [candidate, List.take_take, Nat.min_eq_left hm,hc]
    simpa only [ht] using List.take_left (l₁ := x.take m) (l₂ := unary n)
  rw [family_key i m n _ (candidate_length n j) hm, family_key i m n x hx hm, hp]

private def check (p : Input × Bits × Bits) : Bits :=
  let z := candidate p.1.2.1.length p.2.1.length
  if decide (family (p.1.1,z) = p.1.2.2.1) then z else p.2.2

private theorem poly_check : Poly check := by
  have hn : Poly (fun p : Input × Bits × Bits => p.1.2.1) :=
    Poly.fst.comp (Poly.snd.comp Poly.fst)
  have hj : Poly (fun p : Input × Bits × Bits => p.2.1) := Poly.fst.comp Poly.snd
  have hz : Poly (fun p : Input × Bits × Bits => candidate p.1.2.1.length p.2.1.length) :=
    Poly.take.comp (hn.pair (Poly.append.comp ((codeAt_poly.comp hj).pair (Poly.size.comp hn))))
  have hy : Poly (fun p : Input × Bits × Bits => p.1.2.2.1) :=
    Poly.fst.comp (Poly.snd.comp (Poly.snd.comp Poly.fst))
  exact Poly.branch (Poly.eqB.comp ((poly_family.comp ((Poly.fst.comp Poly.fst).pair hz)).pair hy))
    hz (Poly.snd.comp Poly.snd)

/-- Enumerate possible prefixes, fill the remaining input with ones, and
    retain the latest answer that verifies under the public key. -/
def prefixSearch (d : Nat) : KeyAttack := fun p =>
  indexed check p [] (2 * p.2.1.length^d)

theorem poly_prefixSearch (d : Nat) : Poly (prefixSearch d) := by
  have hn : UPoly (fun p : Input => p.2.1.length) := UPoly.len (Poly.fst.comp Poly.snd)
  have hb (p : Input) (t : Nat) : (indexed check p [] t).length ≤ p.2.1.length := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      simp only [indexed,check]
      split
      · exact Nat.le_of_eq (candidate_length _ _)
      · exact ih
  exact poly_indexed ((UPoly.const 2).mul (hn.pow d)) (Poly.const []) hn poly_check
    (fun p t _ => hb p t)

private theorem search_finds (d n j : Nat) (a y r : Bits) (hj : j < 2*n^d)
    (he : row family a (candidate n j) = y) :
    wins (row family a) (applyKey (prefixSearch d) a) n r y = true := by
  let p : Input := (a,unary n,y,r)
  have good (t : Nat) (ht : j < t) : (indexed check p [] t).length = n ∧
      row family a (indexed check p [] t) = y := by
    induction t with
    | zero => omega
    | succ t ih =>
      simp only [indexed,check,p,unary_length,decide_eq_true_eq]
      split
      · next h => exact ⟨candidate_length _ _, h⟩
      · next h =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt
        · exact False.elim (h he)
        · exact ih hlt
  simpa only [wins,applyKey,prefixSearch,p,unary_length,decide_eq_true_eq] using good _ hj

theorem prefixSearch_wins (d n m i : Nat) (x r : Bits) (hx : x.length = n)
    (hm : m ≤ n) (hd : 2^m ≤ n^d) :
    wins (row family (key i m)) (applyKey (prefixSearch d) (key i m)) n r
      (row family (key i m) x) = true := by
  obtain ⟨j,hj,he⟩ := candidate_cover d n m i x hx hm hd
  exact search_finds d n j _ _ r hj he

/-- A fixed clock suffices on every allowed row that depends only on a
    prefix with polynomially many possible values. -/
theorem small_prefix_perfect (d : Nat) :
    ∃ c N : Nat, ∀ n m i : Nat, N ≤ n → m ≤ n → 2^(key i m).length ≤ n^2 →
      2^m ≤ n^d →
      successes (row family (key i m)) (applyKey (solver family c) (key i m)) c n =
        trials c n := by
  obtain ⟨c,_,N,h⟩ := dominates poly_family (poly_prefixSearch d) 0
  refine ⟨c,N,fun n m i hn hm ha hd => ?_⟩
  let a := key i m
  have hc : 1 ≤ coins c n := Nat.pow_pos (by omega)
  have count (r : Bits) (hr : r ∈ words (coins c n)) :
      hits (row family a) (applyKey (solver family c) a) n r = 2^n := by
    have hlen : (r.take 1).length = coins 0 n := by
      rw [List.length_take,mem_words.mp hr,Nat.min_eq_left hc,coins,Nat.pow_zero]
    unfold hits
    rw [List.filter_eq_self.mpr,words_length]
    intro x hx
    have he := h n hn a x (r.take 1) (r.drop 1) ha (mem_words.mp hx) hlen
      (prefixSearch_wins d n m i x _ (mem_words.mp hx) hm hd)
    rwa [List.take_append_drop] at he
  unfold successes trials
  rw [List.map_congr_left (g := fun _ => 2^n) count,List.map_const',
    List.sum_replicate_nat,words_length]

theorem small_prefix (d : Nat) :
    ∃ c N : Nat, ∀ n m i : Nat, N ≤ n → m ≤ n → 2^(key i m).length ≤ n^2 →
      2^m ≤ n^d → ¬ passes (key i m) c n := by
  obtain ⟨c,N,h⟩ := small_prefix_perfect d
  refine ⟨c,N,fun n m i hn hm ha hd hp => ?_⟩
  have ht : 0 < trials c n := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  unfold passes at hp
  rw [h n m i hn hm ha hd] at hp
  omega

end OWF.Keys
