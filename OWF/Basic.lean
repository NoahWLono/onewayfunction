import Std

namespace OWF
abbrev Bits := List Bool

def words : Nat → List Bits
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

@[simp] theorem words_length (n : Nat) : (words n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

@[simp] theorem mem_words {x : Bits} {n : Nat} : x ∈ words n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih =>
    cases x with
    | nil => simp [words]
    | cons b x => cases b <;> simp [words, ih]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    unfold List.Nodup at *
    rw [words, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    exact ⟨ih.imp (by simp), ih.imp (by simp), by simp⟩

end OWF
