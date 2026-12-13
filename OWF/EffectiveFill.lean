import OWF.EffectiveCost
import OWF.RelModel

namespace OWF.Effective
open Oracle

/-- Extend invalid or missing entries by duplicating the query. -/
def clean (F : Table) : Table :=
  fun x => if (F x).length = x.length + x.length then F x else x++x

/-- Keep P below length n and use F starting at length n. -/
def fill (n : Nat) (P F : Table) : Table :=
  clean (fun x => if x.length < n then P x else F x)

theorem clean_doubles (F : Table) : Rel.Doubles (clean F) := by
  intro x
  unfold clean
  split
  · assumption
  · exact List.length_append

theorem fill_doubles (n : Nat) (P F : Table) : Rel.Doubles (fill n P F) :=
  clean_doubles _

theorem fill_agrees (n : Nat) (P : Table) {m : Nat} {F G : Table} (h : Agrees m F G) :
    Agrees m (fill n P F) (fill n P G) := by
  intro x hx
  simp only [fill,clean,h x hx]

theorem fill_prefix (n : Nat) (P F : Table) : Agrees n (fill n P F) (clean P) := by
  intro x hx
  simp only [fill,clean,if_pos hx]

theorem fill_patch (n : Nat) (P F : Table) (x y : Bits)
    (hx : x.length = n) (hy : y.length = n+n) :
    patch (fill n P F) x y = fill n P (patch F x y) := by
  funext z
  by_cases hz : z = x
  · subst z
    simp [patch,fill,clean,hx,hy]
  · simp only [patch,fill,clean,if_neg hz]

/-- Resampling one entry at the new length is unaffected by the fixed prefix. -/
theorem fill_resample (n m : Nat) (hn : n < m) (P : Table)
    (x : Bits) (hx : x.length = n) (p : Table → Nat) :
    (((worlds m).map (fill n P)).map (fun F =>
      ((words (n+n)).map (fun y => p (patch F x y))).sum)).sum =
    2^(n+n) * (((worlds m).map (fill n P)).map p).sum := by
  rw [List.map_map,List.map_map, ← worlds_resample m n hn x hx (p ∘ fill n P)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro F _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  exact congrArg p (fill_patch n P F x y hx (mem_words.mp hy))

theorem new_cost (E : Nat → Strategy) (n m : Nat) (hn : n < m) (P : Table) :
    (n+1)*(n+2)*((worlds m).map (fun F => cost E n (fill n P F))).sum ≤ (worlds m).length := by
  let fs := (worlds m).map (fill n P)
  have bound (a : Strategy) : (fs.map (count a n)).sum ≤ fs.length * meanBound a n := by
    unfold count meanBound
    rw [sum_map_comm fs (words (a.tapes n)) (fun F r => payoff (a.tree n r) n F),
      Nat.mul_left_comm, ← words_length (a.tapes n)]
    exact sum_map_le_length_mul _ _ _ (fun r _ =>
      resampling_bound (a.tree n r) n fs (fill_resample n m hn P))
  simpa only [fs,List.map_map,List.length_map,Function.comp_def] using
    cost_bound E n fs (fun i _ => bound (E i))

end OWF.Effective
