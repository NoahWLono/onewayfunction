import OWF.Security

namespace OWF

/-- Three bit strings. The first field doubles as a witness length marker. -/
abbrev Query := Bits × Bits × Bits

def InP (L : Query → Prop) : Prop :=
  ∃ D : Test, Poly D ∧ ∀ q, D q = true ↔ L q

def InNP (L : Query → Prop) : Prop :=
  ∃ V : Query × Bits → Bool, Poly V ∧
    ∀ q, L q ↔ ∃ x : Bits, x.length = q.1.length ∧ V (q, x) = true

/-- Decision collapse for the indicated query and certificate interface. -/
def PEqualsNP : Prop := ∀ L, InNP L → InP L

/-- Does output y have a preimage of the requested length with prefix p? -/
def HasExtension (f : Bits → Bits) (q : Query) : Prop :=
  ∃ x : Bits, x.length = q.1.length ∧ f x = q.2.1 ∧ List.IsPrefix q.2.2 x

theorem extension_inNP {f : Bits → Bits} (hf : Poly f) : InNP (HasExtension f) := by
  let V : Query × Bits → Bool := fun z =>
    decide (f z.2 = z.1.2.1) && decide (z.1.2.2 = z.2.take z.1.2.2.length)
  have hp : Poly (fun z : Query × Bits => z.1.2.2) :=
    Poly.snd.comp (Poly.snd.comp Poly.fst)
  refine ⟨V, ?_, fun q => ?_⟩
  · exact Poly.conj
      (Poly.eqB.comp ((hf.comp Poly.snd).pair (Poly.fst.comp (Poly.snd.comp Poly.fst))))
      (Poly.eqB.comp (hp.pair (Poly.take.comp (hp.pair Poly.snd))))
  · simp [V, HasExtension, List.prefix_iff_eq_take]

/-- Append 0 if that prefix is feasible, otherwise append 1. -/
def greedyStep (D : Test) (z : Query × Bits) : Bits :=
  if D (z.1.1, z.1.2.1, z.2 ++ [false]) then z.2 ++ [false] else z.2 ++ [true]

theorem greedyStep_poly {D : Test} (hd : Poly D) : Poly (greedyStep D) := by
  have hb (b : Bool) : Poly (fun z : Query × Bits => z.2 ++ [b]) :=
    Poly.append.comp (Poly.snd.pair (Poly.const [b]))
  exact Poly.branch (hd.comp ((Poly.fst.comp Poly.fst).pair
    ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair (hb false)))) (hb false) (hb true)

@[simp] theorem greedy_length (D : Test) (q : Query) (i : Nat) :
    (iterateBits (greedyStep D) q [] i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterateBits, greedyStep]
    split <;> simp [ih]

def greedy (D : Test) : Attack :=
  fun q => iterateBits (greedyStep D) q [] q.1.length

theorem greedy_poly {D : Test} (hd : Poly D) : Poly (greedy D) :=
  Poly.loop (X := Query) Poly.fst (Poly.const []) Poly.fst (greedyStep_poly hd)
    (fun q i h => by simpa only [greedy_length] using h)

theorem greedy_feasible {D : Test} {f : Bits → Bits}
    (hd : ∀ q, D q = true ↔ HasExtension f q) (q : Query) (p : Bits)
    (hlen : p.length < q.1.length)
    (hp : HasExtension f (q.1, q.2.1, p)) :
    HasExtension f (q.1, q.2.1, greedyStep D (q, p)) := by
  change HasExtension f (q.1, q.2.1, if D (q.1, q.2.1, p ++ [false])
    then p ++ [false] else p ++ [true])
  split
  · exact (hd _).mp ‹_›
  · rename_i hno
    obtain ⟨x, hx, hy, tail, ht⟩ := hp
    change x.length = q.1.length at hx
    change p ++ tail = x at ht
    cases tail with
    | nil =>
      simp only [List.append_nil] at ht
      rw [ht] at hlen
      omega
    | cons b tail =>
      have ok : HasExtension f (q.1, q.2.1, p ++ [b]) :=
        ⟨x, hx, hy, tail, by simpa using ht⟩
      cases b with
      | false => exact False.elim (hno ((hd _).mpr ok))
      | true => exact ok

/-- Greedy search only needs to be correct on the range. -/
theorem greedy_inverts {D : Test} {f : Bits → Bits}
    (hd : ∀ q, D q = true ↔ HasExtension f q) (q : Query)
    (h : HasExtension f (q.1, q.2.1, [])) :
    (greedy D q).length = q.1.length ∧ f (greedy D q) = q.2.1 := by
  have inv (i : Nat) (hi : i ≤ q.1.length) :
      HasExtension f (q.1, q.2.1, iterateBits (greedyStep D) q [] i) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [iterateBits]
      exact greedy_feasible hd q _ (by rw [greedy_length]; exact hi) (ih (by omega))
  have hlen : (greedy D q).length = q.1.length := greedy_length _ _ _
  obtain ⟨x, hx, hy, hp⟩ := inv q.1.length (Nat.le_refl _)
  change x.length = q.1.length at hx
  change List.IsPrefix (greedy D q) x at hp
  have heq := List.prefix_iff_eq_take.mp hp
  rw [hlen, ← hx, List.take_length] at heq
  exact ⟨hlen, by rw [heq]; exact hy⟩

theorem greedy_perfect {D : Test} {f : Bits → Bits}
    (hd : ∀ q, D q = true ↔ HasExtension f q) (k n : Nat) :
    successes f (greedy D) k n = trials k n := by
  have hit (r : Bits) : hits f (greedy D) n r = 2 ^ n := by
    unfold hits
    rw [List.filter_eq_self.mpr, words_length]
    intro x hx
    let q : Query := (unary n, f x, r)
    have he : HasExtension f (q.1, q.2.1, []) :=
      ⟨x, by simpa [q] using hx, rfl, x, rfl⟩
    simpa [wins, q] using greedy_inverts hd q he
  unfold successes trials
  rw [show hits f (greedy D) n = (fun _ => 2 ^ n) from funext hit,
      List.map_const', List.sum_replicate_nat, words_length]

theorem OneWay.prefix_separation {f : Bits → Bits} (hf : OneWay f) :
    InNP (HasExtension f) ∧ ¬ InP (HasExtension f) := by
  refine ⟨extension_inNP hf.1, ?_⟩
  rintro ⟨D, hpoly, hd⟩
  obtain ⟨N, hN⟩ := hf.2 (greedy D) (greedy_poly hpoly) 0 0
  have h := hN N (Nat.le_refl _)
  rw [Nat.pow_zero, Nat.one_mul, greedy_perfect hd] at h
  exact Nat.lt_irrefl _ h

theorem OneWay.not_PEqualsNP {f : Bits → Bits} (hf : OneWay f) : ¬ PEqualsNP :=
  fun h => hf.prefix_separation.2 (h _ hf.prefix_separation.1)

theorem existsOWF_ne (h : ExistsOWF) : ¬ PEqualsNP := by
  obtain ⟨_, hf⟩ := h
  exact hf.not_PEqualsNP

end OWF
