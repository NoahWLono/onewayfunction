import OWF.Difference
import OWF.Counting
import OWF.Fourier

namespace OWF

/-- Decision trees with adaptive coordinate queries and arbitrary leaf constants.
    Trees can be chosen separately for each length, tape and requested output bit. -/
inductive Reads : Nat → (Bits → Bool) → Prop
  | leaf (q : Nat) (b : Bool) : Reads q (fun _ => b)
  | ask {q : Nat} {l r : Bits → Bool} (i : Nat) :
      Reads q l → Reads q r →
      Reads (q+1) (fun y => if bit y i then r y else l y)

theorem Reads.combine {a b : Nat} {f g : Bits → Bool}
    (hf : Reads a f) (hg : Reads b g) (op : Bool → Bool → Bool) :
    Reads (a+b) (fun y => op (f y) (g y)) := by
  induction hf with
  | leaf q c =>
    induction hg with
    | leaf k d => exact .leaf _ _
    | @ask k l r i _ _ il ir =>
      simp only [Nat.add_succ, apply_ite (op c)]
      exact .ask i il ir
  | @ask k l r i _ _ il ir =>
    rw [Nat.succ_add]
    have aux (y : Bits) : op (if bit y i then r y else l y) (g y) = (if bit y i then op (r y) (g y) else op (l y) (g y)) := by split <;> rfl
    simp only [aux]
    exact .ask i il ir

/-- Flip the first m hidden bits. Only the boundary difference can change. -/
def flip : Nat → Bits → Bits
  | 0, x => x
  | _+1, [] => []
  | m+1, b::x => (!b) :: flip m x

@[simp] theorem flip_length (m : Nat) (x : Bits) : (flip m x).length = x.length := by
  induction m generalizing x <;> cases x <;> simp_all [flip]

@[simp] theorem flip_flip (m : Nat) (x : Bits) : flip m (flip m x) = x := by
  induction m generalizing x <;> cases x <;> simp_all [flip]

theorem bit_flip (x : Bits) (m j : Nat) (h : m ≤ x.length) :
    bit (flip m x) j = if j < m then !(bit x j) else bit x j := by
  induction m generalizing x j with
  | zero => simp [flip]
  | succ m ih =>
    cases x with
    | nil => simp at h
    | cons b x =>
      cases j with
      | zero => simp [flip, bit]
      | succ j => simpa [flip, bit] using ih x j (by simpa using h)

theorem unchanged_probe (x : Bits) (i j : Nat) (hi : i < x.length) (hne : i ≠ j) :
    bit (diff (flip (i+1) x)) j = bit (diff x) j := by
  rw [bit_diff, bit_diff, bit_flip _ _ _ hi, bit_flip _ _ _ hi]
  by_cases h : j < i
  · simp [show j < i+1 by omega, show j+1 < i+1 by omega]
  · simp [show ¬ j < i+1 by omega, show ¬ j+1 < i+1 by omega]

theorem flip_le (xs : List Bits) (hd : xs.Nodup) (i : Nat)
    (hc : ∀ x ∈ xs, flip i x ∈ xs) (p : Bits → Bool)
    (hp : ∀ x ∈ xs, p (flip i x) = !(p x)) :
    (xs.filter p).length ≤ (xs.filter (fun x => !(p x))).length := by
  rw [← List.length_map (f := flip i)]
  apply nodup_length_le_of_subset
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (hd.sublist List.filter_sublist)
    intro a b hab e
    exact hab (by simpa using congrArg (flip i) e)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hx,hpx⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hc x hx, by simp [hp x hx, hpx]⟩

private theorem branch_count (xs : List Bits) (b p r : Bits → Bool) :
    (xs.filter (fun x => if b x then p x else r x)).length =
      ((xs.filter b).filter p).length + ((xs.filter (fun x => !(b x))).filter r).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hb : b x <;> cases hp : p x <;> cases hr : r x <;>
      simp only [List.filter_cons, hb, hp, hr, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega


/-- Any target that changes under more independent boundary flips than a
    decision tree can read has exactly zero correlation with its answer. -/
theorem Reads.balanced {q : Nat} {f : Bits → Bool} (hf : Reads q f)
    (p : Bits → Bool) (xs : List Bits) (is : List Nat)
    (hd : xs.Nodup) (hid : is.Nodup) (hl : q < is.length)
    (hs : ∀ x ∈ xs, ∀ i ∈ is, i < x.length ∧ flip (i+1) x ∈ xs ∧
       p (flip (i+1) x) = !(p x)) :
    Balanced (fun x => f (diff x) ^^ p x) xs := by
  induction hf generalizing xs is with
  | leaf q b =>
    obtain ⟨i,hi⟩ : ∃ i, i ∈ is := by cases is <;> simp_all
    have hc := fun x hx => (hs x hx i hi).2.1
    apply Nat.le_antisymm
    · exact flip_le xs hd (i+1) hc _ (by
        intro x hx; simp [(hs x hx i hi).2.2])
    · simpa only [Bool.not_not] using flip_le xs hd (i+1) hc
        (fun x => !(b ^^ p x)) (by intro x hx; simp [(hs x hx i hi).2.2])
  | @ask q l r j _ _ il ir =>
    let get := fun x => bit (diff x) j
    have hlen : q < (is.erase j).length := by rw [List.length_erase]; split <;> omega
    have sub (g : Bool → Bool) :
        ∀ x ∈ xs.filter (fun x => g (get x)), ∀ i ∈ is.erase j,
        i < x.length ∧ flip (i+1) x ∈ xs.filter (fun x => g (get x)) ∧
        p (flip (i+1) x) = !(p x) := by
      intro x hx i hi
      obtain ⟨hx,hg⟩ := List.mem_filter.mp hx
      have hn : i ≠ j := by rintro rfl; exact hid.not_mem_erase hi
      obtain ⟨a,b,c⟩ := hs x hx i (List.erase_sublist.subset hi)
      exact ⟨a, List.mem_filter.mpr ⟨b, by unfold get; rw [unchanged_probe x i j a hn]; exact hg⟩, c⟩
    have hr := ir _ _ (hd.sublist List.filter_sublist) (hid.erase j) hlen (sub id)
    have hl' := il _ _ (hd.sublist List.filter_sublist) (hid.erase j) hlen (sub Bool.not)
    unfold Balanced at *
    have eq (x : Bits) :
        ((if bit (diff x) j then r (diff x) else l (diff x)) ^^ p x) =
        if get x then r (diff x) ^^ p x else l (diff x) ^^ p x := by
      unfold get; split <;> rfl
    simp only [eq, apply_ite Bool.not]
    rw [branch_count, branch_count (b := get) (p := fun x => !(r (diff x) ^^ p x))]
    exact congr (congrArg Nat.add hr) hl'

end OWF
