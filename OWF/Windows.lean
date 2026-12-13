import OWF.Boundary
import OWF.Exclusion

namespace OWF.Windows

abbrev Schedule := Attack → Nat → Nat → Nat

/-- The same attack-specific asymptotic thresholds are used at every horizon. -/
def Pass (T : Schedule) (m : Nat) (f : Bits → Bits) : Prop :=
  ∀ A : Attack, Poly A → ∀ k d n, T A k d ≤ n → n < m →
    n ^ d * successes f A k n < trials k n

theorem schedule_iff (f : Bits → Bits) :
    Secure f ↔ ∃ T, ∀ m, Pass T m f := by
  constructor
  · intro h
    classical
    let T := fun (A : Attack) (k d : Nat) => if ha : Poly A then
      Classical.choose (h A ha k d) else 0
    refine ⟨T,fun _ A ha k d n hn _ => ?_⟩
    simp only [T, dif_pos ha] at hn
    exact Classical.choose_spec (h A ha k d) n hn
  · rintro ⟨T,h⟩ A ha k d
    exact ⟨T A k d,fun n hn => h (n+1) A ha k d n hn (Nat.lt_succ_self _)⟩

theorem same_counts {f g : Bits → Bits} {n : Nat}
    (h : ∀ x : Bits, x.length = n → f x = g x) (A : Attack) (k : Nat) :
    successes f A k n = successes g A k n := by
  unfold successes
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  unfold hits
  apply congrArg List.length
  apply List.filter_congr
  intro x hx
  rw [h x (mem_words.mp hx)]
  by_cases he : (A (unary n,g x,r)).length = n
  · simp only [wins, h _ he]
  · simp [wins, he]

/-- Every finite lookup table can be programmed with nested equality tests. -/
theorem interpolate (F : Bits → Bits) (xs : List Bits) :
    ∃ f : Bits → Bits, Poly f ∧ ∀ x ∈ xs, f x = F x := by
  induction xs with
  | nil => exact ⟨_, Poly.ident, by simp⟩
  | cons z zs ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨_, Poly.branch (Poly.eqB.comp (Poly.ident.pair (Poly.const z)))
      (Poly.const (F z)) hg, ?_⟩
    intro x hx
    by_cases h : x = z
    · simp [h]
    · simpa [h] using he x ((List.mem_cons.mp hx).resolve_left h)

theorem finite_pass {F : Bits → Bits} (hf : Secure F) :
    ∃ T, ∀ m, ∃ f, Poly f ∧ Pass T m f ∧ ∀ x : Bits, x.length < m → f x = F x := by
  obtain ⟨T,ht⟩ := (schedule_iff F).mp hf
  refine ⟨T,fun m => ?_⟩
  obtain ⟨f,hp,he⟩ := interpolate F ((List.range m).flatMap words)
  have h (x : Bits) (hx : x.length < m) : f x = F x :=
    he x (List.mem_flatMap.mpr ⟨x.length,List.mem_range.mpr hx,mem_words.mpr rfl⟩)
  refine ⟨f,hp,?_,h⟩
  intro A ha k d n hn hm
  rw [same_counts (f := f) (g := F) (n := n) (fun x hx => h x (by omega))]
  exact ht m A ha k d n hn hm

/-- Unconditional. Every finite horizon can be covered by an efficient
    program. The program description can depend on the horizon. -/
theorem unbounded_windows : ∃ T, ∀ m, ∃ f, Poly f ∧ Pass T m f := by
  obtain ⟨T,hT⟩ := finite_pass hardMap_secure
  exact ⟨T,fun m => let ⟨f,hp,h,_⟩ := hT m; ⟨f,hp,h⟩⟩

/-- The one-way question in terms of uniform boundedness of program codes.
    The schedule may depend on the attacker, its tape exponent, and degree,
    but it may not depend on the horizon. -/
def BoundedWindows : Prop :=
  ∃ T : Schedule, ∃ B : Nat, ∀ m : Nat, ∃ i : Nat, i < B ∧
    Poly (Oracle.candidate i) ∧ Pass T m (Oracle.candidate i)

theorem recurrent {P : Nat → Nat → Prop} (B : Nat)
    (h : ∀ m, ∃ i, i < B ∧ P i m) :
    ∃ i, i < B ∧ ∀ N : Nat, ∃ m, N ≤ m ∧ P i m := by
  apply Classical.byContradiction
  intro hno
  have aux (b : Nat) (hb : b ≤ B) : ∃ N : Nat, ∀ m, N ≤ m → ∀ i, i < b → ¬ P i m := by
    induction b with
    | zero => exact ⟨0,by intros; omega⟩
    | succ b ih =>
      obtain ⟨K,hK⟩ := ih (by omega)
      have he : ¬ ∀ N, ∃ m, N ≤ m ∧ P b m := fun hn => hno ⟨b,hb,hn⟩
      obtain ⟨L,hL⟩ := Classical.not_forall.mp he
      refine ⟨max K L,fun m hm i hi hp => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
      · exact hL ⟨m,by omega,hp⟩
      · exact hK m (by omega) i hlt hp
  obtain ⟨N,hN⟩ := aux B (Nat.le_refl _)
  obtain ⟨i,hi,hp⟩ := h N
  exact hN N (Nat.le_refl _) i hi hp

theorem bounded_iff : BoundedWindows ↔ ExistsOWF := by
  constructor
  · rintro ⟨T,B,h⟩
    obtain ⟨i,_,hi⟩ := recurrent (P := fun i m =>
      Poly (Oracle.candidate i) ∧ Pass T m (Oracle.candidate i)) B h
    obtain ⟨_,_,hp,_⟩ := hi 0
    refine ⟨Oracle.candidate i,hp,fun A ha k d => ⟨T A k d,fun n hn => ?_⟩⟩
    obtain ⟨m,hm,_,he⟩ := hi (n+1)
    exact he A ha k d n hn hm
  · rintro ⟨f,hp,hs⟩
    obtain ⟨i,rfl⟩ := Oracle.covers_poly hp
    obtain ⟨T,hT⟩ := (schedule_iff _).mp hs
    exact ⟨T,i+1,fun m => ⟨i,Nat.lt_succ_self _,hp,hT m⟩⟩


/-- In fact the finite programs may be *exactly self-inverting*. -/
theorem finite_involutions :
    ∃ T, ∀ m, ∃ f, Poly f ∧ Pass T m f ∧ (∀ x, f (f x) = x) := by
  obtain ⟨T,hT⟩ := finite_pass hardMap_secure
  refine ⟨T,fun m => ?_⟩
  obtain ⟨g,hg,hpass,he⟩ := hT m
  let f : Bits → Bits := fun x => if x.length < m then g x else x
  have small (x : Bits) (hx : x.length < m) : f x = hardMap x := by
    simp [f, hx, he x hx]
  have flag : Poly (fun x : Bits => decide (x.length < m)) := by
    have test := Poly.eqB.comp ((Poly.take.comp
      ((Poly.const (unary m)).pair Poly.size)).pair (Poly.const (unary m)))
    have eq (x : Bits) : (unary x.length).take (unary m).length = unary m ↔ m ≤ x.length := by
      constructor
      · intro e
        have := congrArg List.length e
        simp only [List.length_take, unary_length] at this
        omega
      · intro h
        simp [unary, List.take_replicate, Nat.min_eq_left h]
    have hn := Poly.branch test (Poly.flag false) (Poly.flag true)
    simp only [eq] at hn
    have ht (l : Nat) : (!decide (m ≤ l)) = decide (l < m) := by
      by_cases h : m ≤ l
      · simp [h, Nat.not_lt.mpr h]
      · simp [h, Nat.lt_of_not_ge h]
    simpa [ht] using hn
  refine ⟨f, by simpa [f] using Poly.branch flag hg Poly.ident, ?_, ?_⟩
  · intro A ha k d n hn hm
    rw [same_counts (f := f) (g := g) (n := n)
      (fun x hx => by simp [f, hx, hm])]
    exact hpass A ha k d n hn hm
  · intro x
    by_cases h : x.length < m
    · rw [small x h, small (hardMap x) (by simpa [hardMap] using h)]
      exact Diagonal.self_inverse _ _
    · simp [f,h]

theorem involutions_escape (T : Schedule) (B : Nat) :
    ∃ N, ∀ m : Nat, N ≤ m → ∀ i, i < B → Poly (Oracle.candidate i) →
      (∀ x, Oracle.candidate i (Oracle.candidate i x) = x) → ¬ Pass T m (Oracle.candidate i) := by
  induction B with
  | zero => exact ⟨0,by intros; omega⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    let f := Oracle.candidate B
    have aux : ∃ K : Nat, ∀ m, K ≤ m → Poly f → (∀ x, f (f x) = x) → ¬ Pass T m f := by
      by_cases h : Poly f ∧ (∀ x, f (f x) = x)
      · have he : ¬ ∀ m, Pass T m f := fun hw =>
          involution_not_oneWay h.2 ⟨h.1, (schedule_iff f).mpr ⟨T,hw⟩⟩
        obtain ⟨K,hK⟩ := Classical.not_forall.mp he
        exact ⟨K,fun m hm _ _ hp => hK (fun A ha k d n hn hk =>
          hp A ha k d n hn (Nat.lt_of_lt_of_le hk hm))⟩
      · exact ⟨0,fun _ _ hp hi => False.elim (h ⟨hp,hi⟩)⟩
    obtain ⟨K,hK⟩ := aux
    refine ⟨max K N,fun m hm i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
    · exact hK m (by omega)
    · exact hN m (by omega) i hi

end OWF.Windows
