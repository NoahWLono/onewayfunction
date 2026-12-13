import OWF.Mask

namespace OWF.Oracle

abbrev Table := Bits → Bits

def patch (F : Table) (x y : Bits) : Table := fun z => if z = x then y else F z

def assignments (ys : Bits → List Bits) : List Bits → List Table
  | [] => [fun _ => []]
  | a :: xs => (assignments ys xs).flatMap (fun F => (ys a).map (patch F a))

def tables (n : Nat) : List Table := assignments (fun _ => words (n+n)) (words n)

theorem assignments_length (ys xs : List Bits) :
    (assignments (fun _ => ys) xs).length = ys.length ^ xs.length := by
  induction xs with
  | nil => simp [assignments]
  | cons a xs ih =>
    rw [assignments, List.length_flatMap]
    simp [List.map_const', List.sum_replicate_nat, ih, Nat.pow_succ]

theorem tables_length (n : Nat) : (tables n).length = (2 ^ (n+n)) ^ (2 ^ n) := by
  simp [tables, assignments_length]

theorem tables_pos (n : Nat) : 0 < (tables n).length := by
  rw [tables_length]
  exact Nat.pow_pos (Nat.pow_pos (by decide))

theorem assignments_spec {ys : Bits → List Bits} {xs : List Bits} {F : Table} (h : F ∈ assignments ys xs)
    (x : Bits) : if x ∈ xs then F x ∈ ys x else F x = [] := by
  induction xs generalizing F with
  | nil =>
    simp [assignments] at h
    simp [h]
  | cons a xs ih =>
    rw [assignments] at h
    obtain ⟨G,hG,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    by_cases hx : x = a
    · simp [patch, hx, hy]
    · simpa [patch, hx] using ih hG

theorem tables_len {n : Nat} {F : Table} (h : F ∈ tables n)
    {x : Bits} (hx : x.length = n) : (F x).length = n+n := by
  unfold tables at h
  simpa [hx] using assignments_spec h x

theorem tables_off {n : Nat} {F : Table} (h : F ∈ tables n)
    {x : Bits} (hx : x.length ≠ n) : F x = [] := by
  unfold tables at h
  simpa [hx] using assignments_spec h x

private theorem sum_flatMap {α : Type} (xs : List α) (f : α → List Nat) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  have h (l m : List Nat) : (l ++ m).sum = l.sum + m.sum := by
    induction l <;> simp [*, Nat.add_assoc]
  induction xs <;> simp [*, h]

private theorem factor {α : Type} (xs : List α) (f : α → Nat) (b : Nat) :
    (xs.map (fun x => b * f x)).sum = b * (xs.map f).sum := by
  induction xs <;> simp [*, Nat.mul_add]

private theorem sum_cons (ys : Bits → List Bits) (a : Bits) (xs : List Bits) (p : Table → Nat) :
    ((assignments ys (a :: xs)).map p).sum =
    ((assignments ys xs).map (fun F => ((ys a).map (fun y => p (patch F a y))).sum)).sum := by
  simp [assignments, List.map_flatMap, sum_flatMap, Function.comp_def]

private theorem patch_same (F : Table) (x a b : Bits) :
    patch (patch F x a) x b = patch F x b := by
  funext z
  by_cases h : z = x <;> simp [patch, h]

private theorem patch_swap (F : Table) (x a u v : Bits) (h : x ≠ a) :
    patch (patch F a u) x v = patch (patch F x v) a u := by
  funext z
  by_cases hz : z = x
  · simp [patch, hz, h]
  · simp [patch, hz]

private theorem resample_aux (ys : Bits → List Bits) (xs : List Bits) (x : Bits) (hx : x ∈ xs) (p : Table → Nat) :
    ((assignments ys xs).map (fun F => ((ys x).map (fun y => p (patch F x y))).sum)).sum =
    (ys x).length * ((assignments ys xs).map p).sum := by
  induction xs generalizing p with
  | nil => contradiction
  | cons a xs ih =>
    rw [sum_cons, sum_cons ys a xs p]
    by_cases ha : x = a
    · subst x
      simp only [patch_same, List.map_const', List.sum_replicate_nat, factor]
    · have hm : x ∈ xs := (List.mem_cons.mp hx).resolve_left ha
      refine Eq.trans ?_ (ih hm (fun F => ((ys a).map (fun y => p (patch F a y))).sum))
      congr 1
      apply List.map_congr_left
      intro F _
      simp only [fun u v => patch_swap F x a u v ha]
      exact sum_map_comm (ys a) (ys x) (fun u v => p (patch (patch F x v) a u))

theorem resample (n : Nat) (x : Bits) (hx : x.length = n) (p : Table → Nat) :
    ((tables n).map (fun F => ((words (n+n)).map (fun y => p (patch F x y))).sum)).sum =
      2 ^ (n+n) * ((tables n).map p).sum := by
  simpa only [words_length, tables] using
    resample_aux (fun _ => words (n+n)) (words n) x (mem_words.mpr hx) p

private theorem assignments_complete {ys : Bits → List Bits} {xs : List Bits} (hd : xs.Nodup) (F : Table)
    (h : ∀ x : Bits, if x ∈ xs then F x ∈ ys x else F x = []) : F ∈ assignments ys xs := by
  induction xs generalizing F with
  | nil =>
    have he : F = (fun _ => []) := by funext x; simpa using h x
    simp [assignments, he]
  | cons a xs ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp hd
    rw [assignments]
    refine List.mem_flatMap.mpr ⟨patch F a [], ih hd _ ?_, ?_⟩
    · intro x
      by_cases hx : x = a
      · simp [patch, hx, ha]
      · simpa [patch, hx] using h x
    · refine List.mem_map.mpr ⟨F a, by simpa using h a, ?_⟩
      funext x
      by_cases hx : x = a <;> simp [patch, hx]

theorem mem_tables {n : Nat} {F : Table} :
    F ∈ tables n ↔ ∀ x : Bits, if x.length = n then (F x).length = n+n else F x = [] := by
  constructor
  · intro h x
    split
    · exact tables_len h ‹_›
    · exact tables_off h ‹_›
  · intro h
    apply assignments_complete (words_nodup n)
    simpa using h

private theorem assignments_nodup {ys : Bits → List Bits} {xs : List Bits}
    (hy : ∀ x, (ys x).Nodup) (hx : xs.Nodup) : (assignments ys xs).Nodup := by
  induction xs with
  | nil => simp [assignments]
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp hx
    unfold List.Nodup
    rw [assignments, List.pairwise_flatMap]
    constructor
    · intro F _
      rw [List.pairwise_map]
      apply List.Pairwise.imp _ (hy a)
      intro y z hne he
      exact hne (by simpa [patch] using congrFun he a)
    · apply List.Pairwise.imp_of_mem _ (ih hx)
      intro F G hF hG hne u hu v hv he
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
      apply hne
      funext x
      by_cases h : x = a
      · have hf : F a = [] := by simpa [ha] using assignments_spec hF a
        have hg : G a = [] := by simpa [ha] using assignments_spec hG a
        simp [h, hf, hg]
      · simpa [patch, h] using congrFun he x

/-- Every admissible oracle appears exactly once. -/
theorem tables_nodup (n : Nat) : (tables n).Nodup :=
  assignments_nodup (fun _ => words_nodup _) (words_nodup _)


def domain : Nat → List Bits
  | 0 => []
  | m+1 => domain m ++ words m

@[simp] theorem mem_domain {x : Bits} {m : Nat} : x ∈ domain m ↔ x.length < m := by
  induction m with
  | zero => simp [domain]
  | succ m ih => rw [domain, List.mem_append, ih, mem_words]; omega

theorem domain_nodup (m : Nat) : (domain m).Nodup := by
  induction m with
  | zero => simp [domain]
  | succ m ih =>
    unfold List.Nodup
    rw [domain, List.pairwise_append]
    refine ⟨ih,words_nodup _,?_⟩
    intro a ha b hb he
    subst b
    exact Nat.ne_of_lt (mem_domain.mp ha) (mem_words.mp hb)

/-- Finite product of uniform function spaces at lengths 0 through m−1. -/
def worlds (m : Nat) : List Table :=
  assignments (fun x => words (x.length + x.length)) (domain m)

theorem worlds_nodup (m : Nat) : (worlds m).Nodup :=
  assignments_nodup (fun _ => words_nodup _) (domain_nodup m)

theorem mem_worlds {m : Nat} {F : Table} :
    F ∈ worlds m ↔ ∀ x : Bits, if x.length < m then (F x).length = x.length + x.length
      else F x = [] := by
  constructor
  · intro h x
    unfold worlds at h
    simpa using assignments_spec h x
  · intro h
    apply assignments_complete (domain_nodup m)
    simpa using h

theorem worlds_pos (m : Nat) : 0 < (worlds m).length := by
  let F : Table := fun x => if x.length < m then x ++ x else []
  have h : F ∈ worlds m := by
    rw [mem_worlds]
    intro x
    split <;> simp [F, *]
  exact List.length_pos_of_mem h

theorem worlds_len {m : Nat} {F : Table} (h : F ∈ worlds m) {x : Bits} (hx : x.length < m) :
    (F x).length = x.length + x.length :=
  by simpa [hx] using mem_worlds.mp h x

theorem worlds_off {m : Nat} {F : Table} (h : F ∈ worlds m) {x : Bits} (hx : m ≤ x.length) :
    F x = [] :=
  by simpa [Nat.not_lt.mpr hx] using mem_worlds.mp h x

theorem worlds_resample (m n : Nat) (hn : n < m) (x : Bits) (hx : x.length = n)
    (p : Table → Nat) :
    ((worlds m).map (fun F => ((words (n+n)).map (fun y => p (patch F x y))).sum)).sum =
      2 ^ (n+n) * ((worlds m).map p).sum := by
  simpa only [worlds, hx, words_length] using
    resample_aux (fun z => words (z.length + z.length)) (domain m) x
      (mem_domain.mpr (hx ▸ hn)) p

end OWF.Oracle
