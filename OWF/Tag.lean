import OWF.Security

/-!
## Allowing preimages of arbitrary length

The security parameter remains the length of the sampled input. The attacker
receives that parameter in unary. Any preimage counts as a successful answer.
Adding a self-delimiting length field preserves efficiency and converts the
two inversion experiments exactly, including their random tapes.
-/

namespace OWF

def anyWins (f : Bits → Bits) (A : Attack) (n : Nat) (r y : Bits) : Bool :=
  decide (f (A (unary n, y, r)) = y)

def anyHits (f : Bits → Bits) (A : Attack) (n : Nat) (r : Bits) :=
  ((words n).filter (fun x => anyWins f A n r (f x))).length

def anySuccesses (f : Bits → Bits) (A : Attack) (k n : Nat) :=
  ((words (coins k n)).map (anyHits f A n)).sum

def AnySecure (f : Bits → Bits) : Prop :=
  ∀ A : Attack, Poly A → ∀ k d : Nat, ∃ N, ∀ n : Nat, N ≤ n →
    n ^ d * anySuccesses f A k n < trials k n

def AnyOneWay (f : Bits → Bits) : Prop := Poly f ∧ AnySecure f
def ExistsAnyOWF : Prop := ∃ f, AnyOneWay f

theorem successes_le_any (f : Bits → Bits) (A : Attack) (k n : Nat) :
    successes f A k n ≤ anySuccesses f A k n := by
  have h (r : Bits) : hits f A n r ≤ anyHits f A n r := by
    have eq : ((words n).filter (fun x => anyWins f A n r (f x))).filter
        (fun x => decide ((A (unary n, f x, r)).length = n)) =
        (words n).filter (fun x => wins f A n r (f x)) := by
      rw [List.filter_filter]
      simp only [wins, anyWins, Bool.decide_and]
    unfold hits anyHits
    rw [← eq]
    exact List.filter_sublist.length_le
  unfold successes anySuccesses
  induction words (coins k n) with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h r) ih

theorem AnySecure.secure {f : Bits → Bits} (h : AnySecure f) : Secure f := by
  intro A ha k d
  obtain ⟨N, hN⟩ := h A ha k d
  exact ⟨N, fun n hn => Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (successes_le_any f A k n)) (hN n hn)⟩

theorem AnyOneWay.oneWay {f : Bits → Bits} (h : AnyOneWay f) : OneWay f :=
  ⟨h.1, h.2.secure⟩

/-- Prefix the output with n ones followed by one zero. -/
def Tag (f : Bits → Bits) (x : Bits) := unary x.length ++ [false] ++ f x

private theorem tag_code (n m : Nat) (y z : Bits) :
    unary n ++ [false] ++ y = unary m ++ [false] ++ z ↔ n = m ∧ y = z := by
  induction n generalizing m with
  | zero => cases m <;> simp [unary, List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp [unary, List.replicate_succ]
    | succ m => simpa [unary, List.replicate_succ] using ih m

theorem tag_eq (f : Bits → Bits) (x z : Bits) :
    Tag f x = Tag f z ↔ x.length = z.length ∧ f x = f z :=
  tag_code _ _ _ _

theorem tag_poly_iff (f : Bits → Bits) : Poly (Tag f) ↔ Poly f := by
  have head : Poly (fun x : Bits => unary x.length ++ [false]) :=
    Poly.append.comp (Poly.size.pair (Poly.const [false]))
  constructor
  · intro h
    have eq : (fun x : Bits => (Tag f x).drop (unary x.length ++ [false]).length) = f := by
      funext x
      exact List.drop_left
    rw [← eq]
    exact Poly.drop.comp (head.pair h)
  · intro h
    exact Poly.append.comp (head.pair h)

/-- Use an attack on the tagged function by adding the public length field. -/
def addTag (A : Attack) : Attack := fun p => A (p.1, p.1 ++ [false] ++ p.2.1, p.2.2)

/-- Use an attack on the original function by dropping the public length field. -/
def stripTag (A : Attack) : Attack :=
  fun p => A (p.1, p.2.1.drop (p.1 ++ [false]).length, p.2.2)

theorem addTag_poly {A : Attack} (ha : Poly A) : Poly (addTag A) :=
  ha.comp (Poly.fst.pair ((Poly.append.comp
    ((Poly.append.comp (Poly.fst.pair (Poly.const [false]))).pair
    (Poly.fst.comp Poly.snd))).pair (Poly.snd.comp Poly.snd)))

theorem stripTag_poly {A : Attack} (ha : Poly A) : Poly (stripTag A) :=
  ha.comp (Poly.fst.pair ((Poly.drop.comp
    ((Poly.append.comp (Poly.fst.pair (Poly.const [false]))).pair
    (Poly.fst.comp Poly.snd))).pair (Poly.snd.comp Poly.snd)))

theorem addTag_exact (f : Bits → Bits) (A : Attack) (k n : Nat) :
    anySuccesses (Tag f) A k n = successes f (addTag A) k n := by
  unfold anySuccesses successes
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  unfold anyHits hits
  apply congrArg List.length
  apply List.filter_congr
  intro x hx
  simp only [anyWins, wins, tag_eq, addTag]
  simp [Tag, mem_words.mp hx]

theorem stripTag_exact (f : Bits → Bits) (A : Attack) (k n : Nat) :
    anySuccesses (Tag f) (stripTag A) k n = successes f A k n := by
  rw [addTag_exact]
  have eq : addTag (stripTag A) = A := by
    funext p
    simp only [addTag, stripTag, List.drop_left]
  rw [eq]

theorem anySecure_tag_iff (f : Bits → Bits) : AnySecure (Tag f) ↔ Secure f := by
  constructor
  · intro h A ha k d
    simpa only [stripTag_exact] using h (stripTag A) (stripTag_poly ha) k d
  · intro h A ha k d
    simpa only [addTag_exact] using h (addTag A) (addTag_poly ha) k d

theorem anyOneWay_tag_iff (f : Bits → Bits) : AnyOneWay (Tag f) ↔ OneWay f :=
  and_congr (tag_poly_iff f) (anySecure_tag_iff f)

theorem OneWay.anyOneWay_tag {f : Bits → Bits} (hf : OneWay f) : AnyOneWay (Tag f) :=
  (anyOneWay_tag_iff f).mpr hf

theorem existsAnyOWF_iff : ExistsAnyOWF ↔ ExistsOWF := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, hf.oneWay⟩
  · rintro ⟨f, hf⟩
    exact ⟨Tag f, hf.anyOneWay_tag⟩

end OWF
