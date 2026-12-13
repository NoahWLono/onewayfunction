import OWF.Poly

namespace OWF

def joinB (x y : Bits) := unary x.length ++ [false] ++ x ++ y

private def markStep (z : Bits × Bits) : Bits :=
  if decide ((z.1.drop z.2.length).take 1 = [true]) then z.2 ++ [true] else z.2

private def mark (s : Bits) : Bits := iterateBits markStep s [] s.length

def fstB (s : Bits) := (s.drop ((mark s).length + 1)).take (mark s).length

def sndB (s : Bits) := (s.drop ((mark s).length + 1)).drop (mark s).length

@[simp] theorem joinB_length (x y : Bits) : (joinB x y).length = 2*x.length+1+y.length := by
  simp only [joinB, List.length_append, unary_length, List.length_cons, List.length_nil]
  omega

theorem Poly.joinB {X : Type} [Represent X] {f g : X → Bits} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => OWF.joinB (f x) (g x)) :=
  Poly.append.comp ((Poly.append.comp
    ((Poly.append.comp ((Poly.size.comp hf).pair (Poly.const [false]))).pair hf)).pair hg)

private theorem delimit (x y : Bits) (i : Nat) (hi : i ≤ x.length) :
    ((joinB x y).drop i).take 1 = if i < x.length then [true] else [false] := by
  rw [List.take_one, List.head?_drop]
  simp only [joinB, List.append_assoc]
  by_cases h : i < x.length
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [unary, List.getElem?_replicate, h]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp [show i = x.length by omega]

private theorem mark_join (x y : Bits) : (mark (joinB x y)).length = x.length := by
  have inv (i : Nat) :
      (iterateBits markStep (joinB x y) [] i).length = min i x.length := by
    induction i with
    | zero => simp [iterateBits]
    | succ i ih =>
      rw [iterateBits]
      rw [markStep]
      simp only [ih, delimit x y _ (Nat.min_le_right _ _)]
      by_cases h : min i x.length < x.length
      · simp only [h, ↓reduceIte, decide_true, List.length_append, List.length_cons,
          List.length_nil, ih]
        omega
      · simp [h, ih]
        omega
  rw [mark, inv, joinB_length]
  omega

private theorem after_mark (x y : Bits) :
    (joinB x y).drop (x.length + 1) = x ++ y := by
  rw [joinB, List.append_assoc (unary x.length ++ [false]) x y]
  exact (by simpa using List.drop_left (l₁ := unary x.length ++ [false]) (l₂ := x ++ y))

@[simp] theorem fstB_joinB (x y : Bits) : fstB (joinB x y) = x := by
  rw [fstB, mark_join, after_mark, List.take_left]

@[simp] theorem sndB_joinB (x y : Bits) : sndB (joinB x y) = y := by
  rw [sndB, mark_join, after_mark, List.drop_left]

private theorem poly_mark : Poly mark := by
  have hs : Poly markStep :=
    Poly.branch (Poly.eqB.comp
      ((Poly.take.comp ((Poly.const [true]).pair
        (Poly.drop.comp (Poly.snd.pair Poly.fst)))).pair (Poly.const [true])))
      (Poly.append.comp (Poly.snd.pair (Poly.const [true]))) Poly.snd
  have hl (s : Bits) (i : Nat) : (iterateBits markStep s [] i).length ≤ i := by
    induction i with
    | zero => simp [iterateBits]
    | succ i ih =>
      rw [iterateBits]
      rw [markStep]
      split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  exact Poly.loop Poly.ident (Poly.const []) Poly.ident hs
    (fun s i h => Nat.le_trans (hl s i) h)

private theorem poly_body : Poly (fun s : Bits => s.drop ((mark s).length + 1)) := by
  have h := Poly.drop.comp ((Poly.append.comp (poly_mark.pair (Poly.const [false]))).pair
    Poly.ident)
  simpa only [List.length_append, List.length_cons, List.length_nil] using h

theorem poly_fstB : Poly fstB := Poly.take.comp (poly_mark.pair poly_body)

theorem poly_sndB : Poly sndB := Poly.drop.comp (poly_mark.pair poly_body)

end OWF
