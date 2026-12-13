import OWF.Security

/-!
## Enumerating all polynomial attacks

The function algebra allows arbitrary intermediate parameter types. Erase
types into a small value language and prove a simulation by induction on
the algebra derivation. The enumeration may include other functions.
-/

namespace OWF

/-- The sum a+b is the integer square root of this code. -/
def pack (a b : Nat) : Nat := (a+b)*(a+b) + a

private def root (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if (n+1)*(n+1) ≤ i then n+1 else root i n

private theorem root_eq {s i n : Nat} (h : s ≤ n) (lo : s * s ≤ i)
    (hi : i < (s+1)*(s+1)) : root i n = s := by
  induction h with
  | refl => cases s <;> simp [root, lo]
  | @step n hn ih =>
    have hlt := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul (Nat.succ_le_succ hn) (Nat.succ_le_succ hn))
    rw [root, if_neg (Nat.not_le_of_gt hlt), ih]

def unpack (i : Nat) : Nat × Nat :=
  let s := root i i
  let a := i - s * s
  (a, s - a)

@[simp] theorem unpack_pack (a b : Nat) : unpack (pack a b) = (a,b) := by
  have h₀ : a+b ≤ (a+b)*(a+b) := by
    by_cases h : a+b = 0
    · omega
    · exact Nat.le_mul_of_pos_right _ (by omega)
  have hr : root (pack a b) (pack a b) = a+b := by
    apply root_eq
    · unfold pack; omega
    · unfold pack; omega
    · unfold pack; rw [Nat.succ_mul, Nat.mul_succ]; omega
  simp only [unpack, hr]
  unfold pack
  apply Prod.ext <;> simp only <;> omega

private def wordCode : Bits → Nat
  | [] => 0
  | false :: xs => 2 * wordCode xs + 1
  | true :: xs => 2 * wordCode xs + 2

private def wordDecode : Nat → Nat → Bits
  | 0, _ => []
  | n+1, i =>
    if i = 0 then [] else decide ((i-1)%2 = 1) :: wordDecode n ((i-1)/2)

private theorem wordDecode_code (x : Bits) (m : Nat) (h : wordCode x ≤ m) :
    wordDecode m (wordCode x) = x := by
  induction x generalizing m with
  | nil => cases m <;> simp [wordCode, wordDecode]
  | cons a x ih =>
    cases m with
    | zero => cases a <;> simp only [wordCode] at h <;> omega
    | succ m =>
      have hx : wordCode x ≤ m := by cases a <;> simp only [wordCode] at h <;> omega
      have hdiv : (wordCode (a :: x) - 1) / 2 = wordCode x := by
        cases a <;> simp only [wordCode] <;> omega
      have hmod : decide ((wordCode (a :: x) - 1) % 2 = 1) = a := by
        cases a <;> simp [wordCode] <;> omega
      have hn : wordCode (a :: x) ≠ 0 := by cases a <;> simp [wordCode]
      rw [wordDecode, if_neg hn, hdiv, hmod, ih m hx]

private def Value.str : Value → Bits
  | bits s => s
  | _ => []

private def Value.bool : Value → Bool
  | flag b => b
  | _ => false

private def Value.left : Value → Value
  | pair v _ => v
  | _ => bits []

private def Value.right : Value → Value
  | pair _ v => v
  | _ => bits []

private def iterVal (step : Value → Value) (x s : Value) : Nat → Value
  | 0 => s
  | i+1 => step (.pair x (iterVal step x s i))

/-- Fuel bounds the syntax depth, not the running time. The cap witness in
`Poly.loop` is not needed for evaluation. Uncertified programs are allowed. -/
private def run : Nat → Nat → Value → Value
  | 0, _, x => x
  | n+1, c, x =>
    let (op, a) := unpack c
    let (b, d) := unpack a
    let (e, f) := unpack d
    match op with
    | 0 => x
    | 1 => x.left
    | 2 => x.right
    | 3 => .pair (run n b x) (run n d x)
    | 4 => run n b (run n d x)
    | 5 => .bits (wordDecode a a)
    | 6 => .flag (decide (a = 1))
    | 7 => if (run n b x).bool then run n e x else run n f x
    | 8 => .flag (decide (x.left.str = x.right.str))
    | 9 => .bits (unary x.str.length)
    | 10 => .bits (x.left.str ++ x.right.str)
    | 11 => .bits (x.right.str.take x.left.str.length)
    | 12 => .bits (x.right.str.drop x.left.str.length)
    | 13 => .bits (unary (x.left.str.length * x.right.str.length))
    | _ => iterVal (run n f) x (run n e x) (run n b x).str.length

private def Simulates {X Y : Type} [Represent X] [Represent Y]
    (f : X → Y) (m c : Nat) : Prop :=
  ∀ n, m ≤ n → ∀ x, run n c (reprVal x) = reprVal (f x)

private theorem simulate {X Y : Type} [Represent X] [Represent Y]
    {f : X → Y} (h : Poly f) : ∃ m c, Simulates f m c := by
  induction h with
  | ident =>
    refine ⟨1,pack 0 0,?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack]
  | fst =>
    refine ⟨1,pack 1 0,?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack]; rfl
  | snd =>
    refine ⟨1,pack 2 0,?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack]; rfl
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨m,b,hb⟩ := ih₁
    obtain ⟨l,d,hd⟩ := ih₂
    refine ⟨m+l+1,pack 3 (pack b d),?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack, hb n (by omega), hd n (by omega)]
      rfl
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨m,b,hb⟩ := ih₁
    obtain ⟨l,d,hd⟩ := ih₂
    refine ⟨m+l+1,pack 4 (pack b d),?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack, hb n (by omega), hd n (by omega)]
  | const s =>
    refine ⟨1,pack 5 (wordCode s),?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack, wordDecode_code s _ (Nat.le_refl _)]
      rfl
  | flag b =>
    refine ⟨1,pack 6 b.toNat,?_⟩
    rintro (_|n) hn x
    · omega
    · cases b <;> simp only [run, unpack_pack] <;> rfl
  | branch _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨m,b,hb⟩ := ih₁
    obtain ⟨l,e,he⟩ := ih₂
    obtain ⟨k,f,hf⟩ := ih₃
    refine ⟨m+l+k+1,pack 7 (pack b (pack e f)),?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack, hb n (by omega), he n (by omega), hf n (by omega)]
      have hbool (b : Bool) : (reprVal b).bool = b := rfl
      rw [hbool]
      split <;> rfl
  | eqB =>
    refine ⟨1,pack 8 0,?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack]; rfl
  | size =>
    refine ⟨1,pack 9 0,?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack]; rfl
  | append =>
    refine ⟨1,pack 10 0,?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack]; rfl
  | take =>
    refine ⟨1,pack 11 0,?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack]; rfl
  | drop =>
    refine ⟨1,pack 12 0,?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack]; rfl
  | smash =>
    refine ⟨1,pack 13 0,?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack]; rfl
  | @loop X inst ticks init cap step _ _ _ _ _ ih₁ ih₂ _ ih₃ =>
    obtain ⟨m,b,hb⟩ := ih₁
    obtain ⟨l,e,he⟩ := ih₂
    obtain ⟨k,f,hf⟩ := ih₃
    refine ⟨m+l+k+1,pack 14 (pack b (pack e f)),?_⟩
    rintro (_|n) hn x
    · omega
    · simp only [run, unpack_pack, hb n (by omega), he n (by omega)]
      have hit : ∀ i, iterVal (run n f) (reprVal x) (reprVal (init x)) i =
          reprVal (iterateBits step x (init x) i) := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [iterVal, ih, iterateBits]
          exact hf n (by omega) (x, iterateBits step x (init x) i)
      exact hit _

/-- A total enumeration containing all attacks in the algebra. Arbitrary codes
may also describe much slower functions without certified length bounds. -/
def attackAt (i : Nat) : Attack := fun x =>
  (run (unpack i).1 (unpack i).2 (reprVal x)).str

theorem attackAt_complete (A : Attack) (ha : Poly A) : ∃ i, attackAt i = A := by
  obtain ⟨m,c,h⟩ := simulate ha
  refine ⟨pack m c, ?_⟩
  funext x
  simp only [attackAt, unpack_pack, h m (Nat.le_refl _)]
  rfl

/-- Schedule the adversary together with its random-tape exponent. -/
def attackPairAt (i : Nat) : Attack × Nat :=
  (attackAt (unpack i).1, (unpack i).2)

theorem attackPairAt_complete (A : Attack) (ha : Poly A) (k : Nat) :
    ∃ i, attackPairAt i = (A,k) := by
  obtain ⟨j,hj⟩ := attackAt_complete A ha
  exact ⟨pack j k, by simp [attackPairAt,hj]⟩

theorem enum_attacks : ∃ E : Nat → Attack, ∀ A : Attack, Poly A → ∃ i, E i = A :=
  ⟨attackAt, attackAt_complete⟩

theorem enum_attack_pairs :
    ∃ E : Nat → Attack × Nat, ∀ A : Attack, Poly A → ∀ k : Nat, ∃ i, E i = (A,k) :=
  ⟨attackPairAt, attackPairAt_complete⟩

end OWF
