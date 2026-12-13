import OWF.Oracle

namespace OWF.Effective
open Oracle

/-- Replace precisely the oracle entries listed in xs. -/
def replace (xs : List Bits) (T F : Table) : Table :=
  fun z => if z ∈ xs then T z else F z

private theorem replace_cons (x y : Bits) (xs : List Bits) (T F : Table) :
    replace (x :: xs) (patch T x y) F = patch (replace xs T F) x y := by
  funext z
  by_cases hz : z = x <;> simp [replace,patch,hz]

private theorem flat_sum {α : Type} (xs : List α) (f : α → List Nat) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  have h (l r : List Nat) : (l ++ r).sum = l.sum + r.sum := by
    induction l <;> simp [*, Nat.add_assoc]
  induction xs <;> simp [*, h]

private theorem step_sum (ys : Bits → List Bits) (x : Bits) (xs : List Bits)
    (p : Table → Nat) :
    ((assignments ys (x :: xs)).map p).sum =
      ((assignments ys xs).map
        (fun T => ((ys x).map (fun y => p (patch T x y))).sum)).sum := by
  simp [assignments, List.map_flatMap, flat_sum, Function.comp_def]

private theorem step_len (ys : Bits → List Bits) (x : Bits) (xs : List Bits) :
    (assignments ys (x :: xs)).length = (assignments ys xs).length * (ys x).length := by
  rw [assignments, List.length_flatMap]
  simp [List.map_const', List.sum_replicate_nat]

/-- Uniformly replacing a finite set of entries leaves the mean over
all worlds unchanged. Repeated addresses are allowed. -/
theorem replace_mean (m : Nat) (xs : List Bits) (h : ∀ x ∈ xs, x.length < m)
    (p : Table → Nat) :
    let ts := assignments (fun x => words (x.length+x.length)) xs
    (ts.map (fun T => ((worlds m).map (fun F => p (replace xs T F))).sum)).sum =
      ts.length * ((worlds m).map p).sum := by
  dsimp only
  induction xs generalizing p with
  | nil =>
    have he (T F : Table) : replace [] T F = F := by funext z; simp [replace]
    simp [assignments, he]
  | cons x xs ih =>
    let ys := fun x : Bits => words (x.length+x.length)
    let q := fun G : Table => ((ys x).map (fun y => p (patch G x y))).sum
    have hq : ((worlds m).map q).sum = (ys x).length * ((worlds m).map p).sum := by
      rw [show (ys x).length = 2^(x.length+x.length) from words_length _]
      exact worlds_resample m x.length (h x List.mem_cons_self) x rfl p
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) q
    rw [step_sum, step_len, Nat.mul_assoc, ← hq, ← ht]
    apply congrArg List.sum
    apply List.map_congr_left
    intro T _
    simp only [replace_cons]
    exact sum_map_comm (ys x) (worlds m)
      (fun y F => p (patch (replace xs T F) x y))

private theorem assignments_agree (xs : List Bits) (f g : Bits → List Bits)
    (h : ∀ x ∈ xs, f x = g x) : assignments f xs = assignments g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [assignments, assignments, h x List.mem_cons_self,
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

/-- Resampling every address of one particular length preserves the mean. -/
theorem slice_mean (m n : Nat) (hn : n < m) (p : Table → Nat) :
    ((tables n).map (fun T => ((worlds m).map
      (fun F => p (fun x => if x.length = n then T x else F x))).sum)).sum =
      (tables n).length * ((worlds m).map p).sum := by
  have h := replace_mean m (words n) (fun x hx => by rw [mem_words.mp hx]; exact hn) p
  have he : assignments (fun x => words (x.length+x.length)) (words n) = tables n := by
    apply assignments_agree
    intro x hx
    rw [mem_words.mp hx]
  have hr (T F : Table) :
      replace (words n) T F = (fun x => if x.length = n then T x else F x) := by
    funext x
    simp [replace]
  simpa only [he,hr] using h

/-- Events depending only on oracle entries below n have the same mean
at every cutoff m at least n. -/
theorem project (m n : Nat) (hn : n ≤ m) (p : Table → Nat)
    (hp : ∀ F G : Table, Agrees n F G → p F = p G) :
    (worlds n).length * ((worlds m).map p).sum =
      (worlds m).length * ((worlds n).map p).sum := by
  have h := replace_mean m (domain n)
    (fun x hx => Nat.lt_of_lt_of_le (mem_domain.mp hx) hn) p
  have he (T F : Table) : p (replace (domain n) T F) = p T := by
    apply hp
    intro x hx
    simp [replace,hx]
  simpa only [he,List.map_const',List.sum_replicate_nat,Diagonal.mul_sum]
    using h.symm

end OWF.Effective
