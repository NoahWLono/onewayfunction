import OWF.LinearHash

namespace OWF.IP

private def mix (s : Bits) :=
  IL.dot (s.take (s.length / 2)) (s.drop (s.length / 2))

/-- Toggle the first bit by the binary inner product of the two
    halves of the tail. An unmatched final bit is ignored. -/
def mask : Bits → Bits
  | [] => []
  | v :: s => (v ^^ mix s) :: s

theorem mask_eq (v : Bool) (a b : Bits) (h : a.length = b.length) :
    mask (v :: (a++b)) = (v ^^ IL.dot a b) :: (a++b) := by
  have he : (a++b).length / 2 = a.length := by rw [List.length_append]; omega
  rw [mask,mix,he,List.take_left,List.drop_left]

@[simp] theorem mask_length (x : Bits) : (mask x).length = x.length := by
  cases x <;> rfl

@[simp] theorem mask_mask (x : Bits) : mask (mask x) = x := by
  cases x <;> simp [mask,Bool.xor_assoc]

private theorem split_head (n : Nat) (f : Bits → Nat) :
    W (n+1) f = W n (fun s => f (false :: s) + f (true :: s)) := by
  have app (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs <;> simp [*, Nat.add_assoc]
  simp only [W, words, List.map_append, List.map_map, Function.comp_def, app, sum_map_add]

theorem mask_surj (n : Nat) (F : Bits → Nat) :
    W n (fun x => F (mask x)) = W n F := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [split_head, split_head]
    congr 1
    funext s
    rw [mask, mask]
    cases mix s <;> simp [Nat.add_comm]

private def halfStep (p : Bits × Bits) : Bits :=
  if decide (2*(p.2.length+1) ≤ p.1.length) then p.2 ++ [true] else p.2

theorem poly_half : UPoly (fun x : Bits => x.length / 2) := by
  have p := (UPoly.const 2).mul
    ((UPoly.len (X := Bits × Bits) Poly.snd).add (UPoly.const 1))
  have hp : Poly halfStep := Poly.branch (p.le (UPoly.len Poly.fst))
    (Poly.append.comp (Poly.snd.pair (Poly.const [true]))) Poly.snd
  have hi (x : Bits) (i : Nat) :
      (iterateBits halfStep x [] i).length = min i (x.length/2) := by
    induction i with
    | zero => simp [iterateBits]
    | succ i ih =>
      rw [iterateBits, halfStep]
      simp only [ih, decide_eq_true_eq]
      split <;> simp only [List.length_append,List.length_cons,List.length_nil,ih] <;> omega
  have h := Poly.loop Poly.ident (Poly.const []) Poly.ident hp
    (fun x i _ => by rw [hi]; omega)
  have he (n : Nat) : min n (n/2) = n/2 := by omega
  simpa only [hi, he] using Poly.size.comp h

private theorem poly_mix : Poly mix := by
  have h1 := Poly.take.comp (Poly.pair poly_half Poly.ident)
  have h2 := Poly.drop.comp (Poly.pair poly_half Poly.ident)
  simpa only [unary_length] using IL.poly_dot.comp (h1.pair h2)

theorem poly_mask : Poly mask := by
  have ht : Poly (fun x : Bits => x.drop 1) :=
    Poly.drop.comp ((Poly.const [true]).pair Poly.ident)
  have hh : Poly (fun x : Bits => decide (x.take 1 = [true])) :=
    Poly.eqB.comp ((Poly.take.comp ((Poly.const [true]).pair Poly.ident)).pair
      (Poly.const [true]))
  have hs := Poly.branch (poly_mix.comp ht)
    (Poly.branch hh (Poly.const [false]) (Poly.const [true]))
    (Poly.branch hh (Poly.const [true]) (Poly.const [false]))
  have h := Poly.branch (Poly.eqB.comp (Poly.ident.pair (Poly.const []))) (Poly.const [])
    (Poly.append.comp (hs.pair ht))
  refine Eq.mp (congrArg (fun f : Bits → Bits => Poly f) ?_) h
  funext x
  cases x with
  | nil => rfl
  | cons b x =>
    simp only [List.drop_succ_cons, List.drop_zero, mask]
    cases b <;> rcases Bool.eq_false_or_eq_true (mix x) with hm | hm <;> simp [hm]

end OWF.IP
