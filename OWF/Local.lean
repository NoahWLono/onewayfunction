import OWF.Probes

namespace OWF
namespace Local

def width (q : Nat) := 2*q+1
def blocks (n q : Nat) := (n+q) / width q

def interval (n q j : Nat) : List Nat :=
  List.range' (j * width q) (min (width q) (n - j * width q))

theorem mem_interval {n q j i : Nat} :
    i ∈ interval n q j ↔ j * width q ≤ i ∧ i < (j+1) * width q ∧ i < n := by
  simp only [interval, List.mem_range', Nat.one_mul, Nat.succ_mul]
  constructor
  · rintro ⟨d,h,rfl⟩; omega
  · intro h; exact ⟨i - j * width q, by omega, by omega⟩

theorem separate {n q j k i : Nat} (hi : i ∈ interval n q j) (hne : j ≠ k) :
    i < k * width q ∨ (k+1) * width q ≤ i := by
  have h := mem_interval.mp hi
  rcases Nat.lt_or_gt_of_ne hne with hj | hk
  · exact .inl (Nat.lt_of_lt_of_le h.2.1 (Nat.mul_le_mul_right _ hj))
  · exact .inr (Nat.le_trans (Nat.mul_le_mul_right _ hk) h.1)

def target (q j : Nat) (x : Bits) :=
  bit x (j * width q) ^^ bit x ((j+1) * width q)

def guess (a : Bits → Bits) (n q j : Nat) (y : Bits) :=
  bit (a y) (j * width q) ^^
    (if (j+1) * width q < n then bit (a y) ((j+1) * width q) else false)

def cost (n q j : Nat) := q + (if (j+1) * width q < n then q else 0)

theorem enough {n q j : Nat} (hj : j < blocks n q) :
    cost n q j < (interval n q j).length := by
  have ht := (Nat.le_div_iff_mul_le (by unfold width; omega : 0 < width q)).mp
    (show j+1 ≤ (n+q) / width q from hj)
  simp only [cost, interval, List.length_range', Nat.succ_mul] at *
  have e : width q = 2*q+1 := rfl
  split <;> omega

theorem support {n q : Nat} {js : List Nat} (hd : js.Nodup)
    (hj : ∀ j ∈ js, j < blocks n q) :
    (js.flatMap (interval n q)).Nodup ∧
    (js.map (cost n q)).sum + js.length ≤ (js.flatMap (interval n q)).length := by
  induction js with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨ha,hb⟩ := ih hd (fun k hk => hj k (by simp [hk]))
    rw [List.flatMap_cons]
    constructor
    · apply List.pairwise_append.mpr
      refine ⟨List.nodup_range' _, ha, ?_⟩
      intro i hi l hl he
      subst l
      obtain ⟨k,hk,hik⟩ := List.mem_flatMap.mp hl
      have := separate hi (show j ≠ k by rintro rfl; contradiction)
      have := mem_interval.mp hik
      omega
    · have := enough (hj j (by simp))
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_append]
      omega

theorem sensitive {n q : Nat} {js : List Nat} (hd : js.Nodup)
    (x : Bits) (hx : x.length = n) (i : Nat) (hi : i < n) :
    xorAll (js.map (target q)) (flip (i+1) x) =
      if i ∈ js.flatMap (interval n q) then !(xorAll (js.map (target q)) x)
      else xorAll (js.map (target q)) x := by
  induction js with
  | nil => simp [xorAll]
  | cons j js ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have front : target q j (flip (i+1) x) =
        if i ∈ interval n q j then !(target q j x) else target q j x := by
      have h : i+1 ≤ x.length := by omega
      unfold target
      simp only [bit_flip _ _ _ h, bit_flip _ _ _ h, mem_interval]
      rw [Nat.succ_mul]
      split <;> split <;> split <;> first | omega | simp
    have ex (h : i ∈ interval n q j) : i ∉ js.flatMap (interval n q) := by
      intro he
      obtain ⟨k,hk,hik⟩ := List.mem_flatMap.mp he
      have := separate h (show j ≠ k by rintro rfl; contradiction)
      have := mem_interval.mp hik
      omega
    have cons (z : Bits) : xorAll ((j::js).map (target q)) z =
        (target q j z ^^ xorAll (js.map (target q)) z) := rfl
    simp only [cons, cons, front, ih hd, List.flatMap_cons, List.mem_append]
    by_cases h : i ∈ interval n q j
    · simp [h, ex h]
    · by_cases e : i ∈ js.flatMap (interval n q) <;> simp [h,e]

theorem guess_reads {a : Bits → Bits} {q : Nat}
    (ha : ∀ i, Reads q (fun y => bit (a y) i)) (n : Nat) (js : List Nat) :
    Reads (js.map (cost n q)).sum (xorAll (js.map (guess a n q))) := by
  induction js with
  | nil => exact Reads.leaf 0 false
  | cons j js ih =>
    have hg : Reads (cost n q j) (guess a n q j) := by
      unfold cost guess
      by_cases h : (j+1)*width q < n
      · simp only [if_pos h]
        exact (ha _).combine (ha _) (· ^^ ·)
      · simp only [if_neg h]
        exact (ha _).combine (.leaf 0 false) (· ^^ ·)
    rw [List.map_cons, List.sum_cons]
    exact hg.combine ih (· ^^ ·)

def err (a : Bits → Bits) (n q j : Nat) (x : Bits) :=
  guess a n q j (diff x) ^^ target q j x

theorem err_eq (a : Bits → Bits) (n q : Nat) (js : List Nat) (x : Bits) :
    xorAll (js.map (err a n q)) x =
    (xorAll (js.map (guess a n q)) (diff x) ^^ xorAll (js.map (target q)) x) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [xorAll, List.map_cons, List.foldr_cons, err] at *
    rw [ih]
    simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem errors_uniform {a : Bits → Bits} {q : Nat}
    (ha : ∀ i, Reads q (fun y => bit (a y) i)) (n : Nat) :
    2 ^ blocks n q * ((words n).filter (fun x =>
      ((List.range (blocks n q)).map (err a n q)).all (fun e => !(e x)))).length = 2 ^ n := by
  let es := (List.range (blocks n q)).map (err a n q)
  suffices h : ∀ ss : List (Bits → Bool), ss.Sublist es → ss ≠ [] →
      Balanced (xorAll ss) (words n) by
    simpa only [es, List.length_map, List.length_range, words_length] using
      joint_uniform es (words n) h
  intro ss hs hne
  obtain ⟨js,hj,rfl⟩ := List.sublist_map_iff.mp hs
  have hd := List.nodup_range.sublist hj
  have hpos : 0 < js.length := by cases js <;> simp_all
  obtain ⟨hnd,hh⟩ := support (n := n) (q := q) hd
    (fun j h => List.mem_range.mp (hj.subset h))
  rw [funext (err_eq a n q js)]
  apply (guess_reads ha n js).balanced _ _ _ (words_nodup n) hnd (by omega)
  intro x hx i hi
  have hx' := mem_words.mp hx
  obtain ⟨j,hj,hij⟩ := List.mem_flatMap.mp hi
  have hin := (mem_interval.mp hij).2.2
  exact ⟨by omega, by simpa using hx', by simp only [sensitive hd x hx' i hin, if_pos hi]⟩

/-- Exact upper bound for local inversion, including a final short block. -/
theorem upper {a : Bits → Bits} {q : Nat}
    (ha : ∀ i, Reads q (fun y => bit (a y) i)) (n : Nat) :
    2 ^ blocks n q * ((words n).filter (fun x => decide (a (diff x) = x))).length ≤ 2 ^ n := by
  apply Nat.le_trans _ (Nat.le_of_eq (errors_uniform ha n))
  apply Nat.mul_le_mul_left
  apply nodup_length_le_of_subset ((words_nodup n).sublist List.filter_sublist)
  intro x hx
  obtain ⟨hx,he⟩ := List.mem_filter.mp hx
  have he' := of_decide_eq_true he
  refine List.mem_filter.mpr ⟨hx, List.all_eq_true.mpr ?_⟩
  intro e h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  have aux (i : Nat) : (if i < n then bit x i else false) = bit x i := by
    split
    · rfl
    · have := mem_words.mp hx
      simp [bit, List.getElem?_eq_none (by omega : x.length ≤ i)]
  simp only [err, guess, target, he', aux, Bool.xor_self, Bool.not_false]

/-- Restrict every output coordinate of an attack at length n, even with
    the random tape fixed. The bounds do not charge for local computation. -/
def LocalAt (A : Attack) (k n q : Nat) : Prop :=
  ∀ r : Bits, r.length = coins k n → ∀ i,
    Reads q (fun y => bit (A (unary n, y, r)) i)

theorem randomized_upper {A : Attack} {k n q : Nat} (ha : LocalAt A k n q) :
    2 ^ blocks n q * successes diff A k n ≤ trials k n := by
  have aux (rs : List Bits) (hr : ∀ r ∈ rs, r.length = coins k n) :
      2 ^ blocks n q * (rs.map (hits diff A n)).sum ≤ rs.length * 2 ^ n := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have h := upper (a := fun y => A (unary n,y,r)) (ha r (hr r (by simp))) n
      have h' : 2 ^ blocks n q * hits diff A n r ≤ 2 ^ n := by
        apply Nat.le_trans _ h
        apply Nat.mul_le_mul_left
        apply nodup_length_le_of_subset ((words_nodup n).sublist List.filter_sublist)
        intro x hx
        obtain ⟨hx,hx'⟩ := List.mem_filter.mp hx
        exact List.mem_filter.mpr ⟨hx, decide_eq_true (diff_inj (of_decide_eq_true hx').2)⟩
      have ht := ih (fun s hs => hr s (List.mem_cons_of_mem _ hs))
      rw [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons, Nat.succ_mul]
      omega
  simpa only [words_length] using aux (words (coins k n)) (fun _ h => mem_words.mp h)

end Local
end OWF
