import OWF.Stacks

namespace OWF.Stacks

/-- Empty stack i with one pop and one loop test per bit. -/
def clear (i : Nat) : Cmd := .loop i (.pop i)

theorem clear_spec (s : Regs) (i : Nat) :
    Within (clear i) s (put s i []) (2*(s i).length+1) := by
  generalize h : s i = xs
  induction xs generalizing s with
  | nil =>
    have he : put s i [] = s := by
      funext a
      by_cases ha : a = i <;> simp [put, ha, h]
    rw [he]
    exact ⟨1, .done h, by simp⟩
  | cons b xs ih =>
    let r := put s i xs
    have step : Exec (.pop i) s r 1 := by
      simpa [h, r] using Exec.pop (s := s) i
    obtain ⟨u, hr, hu⟩ := ih r (by simp [r, put])
    have he : put r i [] = put s i [] := by
      funext a
      by_cases ha : a = i <;> simp [r, put, ha]
    rw [he] at hr
    exact ⟨_, .more (by simp [h]) step hr, by rw [List.length_cons]; omega⟩

private def moveBit (i j : Nat) : Cmd :=
  .test i (some true) (.push j true) (.push j false) ;;ₛ .pop i

/-- Transfer all bits from i onto j, reversing their order. -/
def move (i j : Nat) : Cmd := .loop i (moveBit i j)

theorem move_spec (s : Regs) (i j : Nat) (hne : i ≠ j) :
    Within (move i j) s (put (put s i []) j ((s i).reverse ++ s j)) (5*(s i).length+1) := by
  generalize h : s i = xs
  induction xs generalizing s with
  | nil =>
    have he : put (put s i []) j ([].reverse ++ s j) = s := by
      funext a
      by_cases ha : a = j
      · simp [put, ha]
      · by_cases hi : a = i <;> simp [put, ha, hi, h, hne]
    rw [he]
    exact ⟨1, .done h, by simp⟩
  | cons b xs ih =>
    let t := put s j (b :: s j)
    let r := put t i xs
    have hp : Exec (.test i (some true) (.push j true) (.push j false)) s t 2 := by
      cases b with
      | false => exact .no (by simp [h]) (.push _ _)
      | true => exact .yes (by simp [h]) (.push _ _)
    have ht : t i = b :: xs := by simp [t, put, hne, h]
    have hpop : Exec (.pop i) t r 1 := by
      simpa [ht, r] using Exec.pop (s := t) i
    have step : Exec (moveBit i j) s r 3 := .seq hp hpop
    obtain ⟨u, hr, hu⟩ := ih r (by simp [r, put])
    have he : put (put r i []) j (xs.reverse ++ r j) =
        put (put s i []) j ((b :: xs).reverse ++ s j) := by
      funext a
      by_cases ha : a = j
      · simp [r, t, put, ha, Ne.symm hne]
      · by_cases hi : a = i <;> simp [r, t, put, ha, hi, hne]
    rw [he] at hr
    exact ⟨_, .more (by simp [h]) step hr, by rw [List.length_cons]; omega⟩

private def restoreBit (i j k : Nat) : Cmd :=
  .test k (some true) (.push i true ;;ₛ .push j true) (.push i false ;;ₛ .push j false)
    ;;ₛ .pop k

private def restore (i j k : Nat) : Cmd := .loop k (restoreBit i j k)

private theorem restore_spec (s : Regs) (i j k : Nat) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : Within (restore i j k) s
      (put (put (put s k []) i ((s k).reverse ++ s i)) j ((s k).reverse ++ s j))
      (7*(s k).length+1) := by
  generalize h : s k = xs
  induction xs generalizing s with
  | nil =>
    have he : put (put (put s k []) i ([].reverse ++ s i)) j ([].reverse ++ s j) = s := by
      funext a
      by_cases ha : a = j
      · simp [put, ha]
      by_cases hi : a = i
      · simp [put, hi, hij]
      by_cases hk : a = k <;> simp [put, ha, hi, hk, h, Ne.symm hik, Ne.symm hjk]
    rw [he]
    exact ⟨1, .done h, by simp⟩
  | cons b xs ih =>
    let t := put (put s i (b :: s i)) j (b :: s j)
    let r := put t k xs
    have hp : Exec (.push i b ;;ₛ .push j b) s t 2 := by
      have hl := Exec.seq (Exec.push (s := s) i b) (Exec.push j b)
      simpa [t, put, Ne.symm hij] using hl
    have ht : t k = b :: xs := by simp [t, put, Ne.symm hik, Ne.symm hjk, h]
    have hpop : Exec (.pop k) t r 1 := by
      simpa [ht, r] using Exec.pop (s := t) k
    have step : Exec (restoreBit i j k) s r 4 := by
      cases b with
      | false => exact .seq (.no (by simp [h]) hp) hpop
      | true => exact .seq (.yes (by simp [h]) hp) hpop
    obtain ⟨u, hr, hu⟩ := ih r (by simp [r, put])
    have he : put (put (put r k []) i (xs.reverse ++ r i)) j (xs.reverse ++ r j) =
        put (put (put s k []) i ((b::xs).reverse ++ s i)) j ((b::xs).reverse ++ s j) := by
      funext a
      by_cases ha : a = j
      · simp [r, t, put, ha, hjk]
      by_cases hi : a = i
      · simp [r, t, put, hi, hij, hik]
      by_cases hk : a = k <;> simp [r, t, put, ha, hi, hk, Ne.symm hjk, Ne.symm hik]
    rw [he] at hr
    exact ⟨_, .more (by simp [h]) step hr, by rw [List.length_cons]; omega⟩

/-- Copy the contents of i to the front of j, using k as empty scratch. -/
def copy (i j k : Nat) : Cmd := move i k ;;ₛ restore i j k

theorem copy_spec (s : Regs) (i j k : Nat) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hk : s k = []) :
    Within (copy i j k) s (put s j (s i ++ s j)) (12*(s i).length+2) := by
  let t := put (put s i []) k ((s i).reverse ++ s k)
  obtain ⟨u, hm, hu⟩ := move_spec s i k hik
  obtain ⟨v, hr, hv⟩ := restore_spec t i j k hij hik hjk
  have htk : t k = (s i).reverse := by simp [t, put, hk]
  have hti : t i = [] := by simp [t, put, hik]
  have htj : t j = s j := by simp [t, put, hjk, Ne.symm hij]
  have he : put (put (put t k []) i ((t k).reverse ++ t i)) j ((t k).reverse ++ t j) =
      put s j (s i ++ s j) := by
    rw [htk, hti, htj, List.reverse_reverse, List.append_nil]
    funext a
    by_cases ha : a = j
    · simp [put, ha]
    by_cases hi : a = i
    · simp [put, hi, hij]
    by_cases hc : a = k <;> simp [t, put, ha, hi, hc, hk, Ne.symm hjk, Ne.symm hik]
  rw [he] at hr
  rw [htk, List.length_reverse] at hv
  exact ⟨_, .seq hm hr, by omega⟩

end OWF.Stacks
