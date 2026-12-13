import OWF.RelModel

namespace OWF.Rel
open Oracle

/-- Encode a payload in a reserved oracle address with a long unary header. -/
def address (m : Nat) (x : Bits) := joinB (unary (m+x.length)) x

def reserved (m : Nat) (w : Bits) : Prop := w = address m (sndB w)

instance (m : Nat) (w : Bits) : Decidable (reserved m w) :=
  inferInstanceAs (Decidable (w = address m (sndB w)))

def Sparse (m : Nat) (F G : Table) : Prop :=
  ∀ w : Bits, ¬ reserved m w → F w = G w

@[simp] theorem address_raw (m : Nat) (x : Bits) : sndB (address m x) = x := by
  simp [address]

theorem address_length (m : Nat) (x : Bits) :
    (address m x).length = 2*m + 3*x.length + 1 := by
  simp only [address, joinB_length, unary_length]
  omega

theorem address_poly (m : Nat) : Poly (address m) :=
  Poly.joinB ((UPoly.const m).add (UPoly.len Poly.ident)) Poly.ident

theorem Sparse.agree {m : Nat} {F G : Table} (h : Sparse m F G) :
    Agrees m F G := by
  intro w hw
  apply h
  intro hr
  have he := congrArg List.length (show w = address m (sndB w) from hr)
  rw [address_length] at he
  omega

/-- A word of length n at which the tables differ has a uniquely decodable
payload of length (n-1-2m)/3. Counting those payloads bounds the support. -/
theorem Sparse.bound {m : Nat} {F G : Table} (h : Sparse m F G) (n : Nat) :
    ((words n).filter (fun w => decide (F w ≠ G w))).length ≤ 2^(n/3) := by
  let k := (n-1-2*m)/3
  have hc : ((words k).map (address m)).length ≤ 2^(n/3) := by
    rw [List.length_map, words_length]
    exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  apply Nat.le_trans _ hc
  apply nodup_length_le_of_subset ((words_nodup n).sublist List.filter_sublist)
  intro w hw
  obtain ⟨hw,hd⟩ := List.mem_filter.mp hw
  have hr : w = address m (sndB w) :=
    Classical.byContradiction (fun hn => of_decide_eq_true hd (h w hn))
  have he := congrArg List.length hr
  rw [address_length, mem_words.mp hw] at he
  exact List.mem_map.mpr ⟨sndB w, mem_words.mpr (by unfold k; omega), hr.symm⟩

end OWF.Rel
