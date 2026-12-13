import OWF.Security

namespace OWF

def bit (x : Bits) (i : Nat) : Bool := x[i]?.getD false

def diff : Bits → Bits
  | [] => []
  | b :: xs => (b ^^ bit xs 0) :: diff xs

@[simp] theorem diff_length (x : Bits) : (diff x).length = x.length := by
  induction x <;> simp [diff, *]

theorem bit_diff (x : Bits) (i : Nat) : bit (diff x) i = (bit x i ^^ bit x (i+1)) := by
  induction x generalizing i with
  | nil => simp [diff, bit]
  | cons a x ih =>
    cases i with
    | zero => simp [diff, bit]
    | succ i => simpa [bit, diff] using ih i

theorem diff_inj {x y : Bits} (h : diff x = diff y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [diff]
  | cons a xs ih =>
    cases y with
    | nil => simp [diff] at h
    | cons b ys =>
      obtain ⟨hab,hxy⟩ := List.cons.inj h
      have := ih hxy
      subst ys
      cases a <;> cases b <;> cases he : bit xs 0 <;> simp_all

/-- Suffix parity in each position, including the bit at that position. -/
def suffixXor : Bits → Bits
  | [] => []
  | b :: xs => (b ^^ bit (suffixXor xs) 0) :: suffixXor xs

@[simp] theorem suffixXor_length (x : Bits) : (suffixXor x).length = x.length := by
  induction x <;> simp [suffixXor, *]

@[simp] theorem diff_suffixXor (x : Bits) : diff (suffixXor x) = x := by
  induction x <;> simp [suffixXor, diff, *, Bool.xor_assoc]

@[simp] theorem suffixXor_diff (x : Bits) : suffixXor (diff x) = x :=
  diff_inj (diff_suffixXor _)

private theorem poly_head : Poly (fun x : Bits => bit x 0) := by
  have h : Poly (fun x : Bits => decide (x.take 1 = [true])) :=
    Poly.eqB.comp ((Poly.take.comp ((Poly.const [true]).pair Poly.ident)).pair
      (Poly.const [true]))
  have he : (fun x : Bits => decide (x.take 1 = [true])) = (fun x : Bits => bit x 0) := by
    funext x
    cases x with
    | nil => rfl
    | cons a xs => cases a <;> rfl
  exact he ▸ h

private theorem poly_xor {X : Type} [Represent X] {p q : X → Bool} (hp : Poly p) (hq : Poly q) :
    Poly (fun x => p x ^^ q x) := by
  have h := Poly.branch hp (Poly.branch hq (Poly.flag false) (Poly.flag true)) hq
  have he : (fun x => if p x then (if q x then false else true) else q x) =
      (fun x => p x ^^ q x) := by
    funext x
    cases p x <;> cases q x <;> rfl
  exact he ▸ h

private def suffixStep (g : Bits × Bits → Bool) (z : Bits × Bits) : Bits :=
  let remaining := (z.1.drop z.2.length).drop 1
  g (z.1.drop remaining.length, z.2) :: z.2

private theorem poly_suffixStep {g : Bits × Bits → Bool} (hg : Poly g) :
    Poly (suffixStep g) := by
  have hp : Poly (fun z : Bits × Bits =>
      g (z.1.drop ((z.1.drop z.2.length).drop 1).length, z.2)) :=
    hg.comp ((Poly.drop.comp ((Poly.drop.comp ((Poly.const [true]).pair
      (Poly.drop.comp (Poly.snd.pair Poly.fst)))).pair Poly.fst)).pair Poly.snd)
  have h := Poly.append.comp
    ((Poly.branch hp (Poly.const [true]) (Poly.const [false])).pair Poly.snd)
  have he : ∀ b : Bool, (if b then [true] else [false]) = [b] := by
    intro b
    cases b <;> rfl
  simpa only [he, List.singleton_append] using h

private theorem poly_from_suffix {f : Bits → Bits} {g : Bits × Bits → Bool}
    (hg : Poly g) (hlen : ∀ x, (f x).length = x.length) (hz : f [] = [])
    (hcons : ∀ b xs, f (b :: xs) = g (b :: xs, f xs) :: f xs) : Poly f := by
  have hinv : ∀ x : Bits, ∀ i, i ≤ x.length →
      iterateBits (suffixStep g) x [] i = f (x.drop (x.length - i)) := by
    intro x i hi
    induction i with
    | zero => simp [iterateBits, hz]
    | succ i ih =>
      rw [iterateBits, ih (by omega)]
      unfold suffixStep
      simp only [hlen, List.length_drop]
      rw [show x.length - (x.length - (x.length - i)) - 1 = x.length - (i+1) by omega]
      have he : x.drop (x.length - (i+1)) =
          x[x.length - (i+1)] :: x.drop (x.length - i) := by
        rw [List.drop_eq_getElem_cons (show x.length - (i+1) < x.length by omega)]
        rw [show x.length - (i+1) + 1 = x.length - i by omega]
      rw [he, hcons]
  have h := Poly.loop Poly.ident (Poly.const []) Poly.ident (poly_suffixStep hg)
    (fun x i hi => by rw [hinv x i hi, hlen, List.length_drop]; omega)
  have he : (fun x : Bits => iterateBits (suffixStep g) x [] x.length) = f := by
    funext x
    simp [hinv x x.length (Nat.le_refl _)]
  exact he ▸ h

theorem poly_diff : Poly diff := by
  apply poly_from_suffix (g := fun z => bit z.1 0 ^^ bit (z.1.drop 1) 0)
    _ diff_length rfl (fun b xs => rfl)
  exact poly_xor (poly_head.comp Poly.fst)
    (poly_head.comp (Poly.drop.comp ((Poly.const [true]).pair Poly.fst)))

theorem poly_suffixXor : Poly suffixXor := by
  apply poly_from_suffix (g := fun z => bit z.1 0 ^^ bit z.2 0)
    _ suffixXor_length rfl (fun b xs => rfl)
  exact poly_xor (poly_head.comp Poly.fst) (poly_head.comp Poly.snd)

def diffInverter : Attack := fun z => suffixXor z.2.1

theorem poly_diffInverter : Poly diffInverter :=
  poly_suffixXor.comp (Poly.fst.comp Poly.snd)

theorem diff_hits (n : Nat) (r : Bits) : hits diff diffInverter n r = 2 ^ n := by
  unfold hits
  rw [List.filter_eq_self.mpr, words_length]
  intro x hx
  simp [wins, diffInverter, mem_words.mp hx]

theorem diff_successes (k n : Nat) :
    successes diff diffInverter k n = trials k n := by
  unfold successes trials
  rw [show hits diff diffInverter n = (fun _ => 2 ^ n) by
        funext r
        exact diff_hits n r, List.map_const', List.sum_replicate_nat, words_length]

theorem diff_not_oneWay : ¬ OneWay diff := by
  intro h
  obtain ⟨N,hN⟩ := h.2 diffInverter poly_diffInverter 0 0
  simpa [diff_successes] using hN N (Nat.le_refl _)

end OWF
