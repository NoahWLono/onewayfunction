import OWF.Poly

/-!
## Polynomial bounds on data and evaluation

A call is charged the sizes of its input and output, plus the charges of
all subcalls. The aggregate charge includes intermediate values in loops.
This is a structural cost model, not a machine-time equivalence theorem.
-/

namespace OWF

def Value.weight : Value → Nat
  | .bits s => s.length + 2
  | .flag _ => 2
  | .pair x y => x.weight + y.weight

def weight {X : Type} [Represent X] (x : X) : Nat := (reprVal x).weight

section

variable {X Y : Type} [Represent X] [Represent Y]

@[simp] theorem weight_bits (s : Bits) : weight s = s.length + 2 := rfl
@[simp] theorem weight_flag (b : Bool) : weight b = 2 := rfl
@[simp] theorem weight_pair (p : X × Y) : weight p = weight p.1 + weight p.2 := rfl

theorem weight_min (x : X) : 2 ≤ weight x := by
  unfold weight
  induction reprVal x <;> simp only [Value.weight] <;> omega

def Bound (c : X → Nat) : Prop := ∃ k : Nat, ∀ x, c x ≤ weight x ^ k

theorem Bound.weaken {c d : X → Nat} (h : Bound c) (h' : ∀ x, d x ≤ c x) : Bound d := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, fun x => Nat.le_trans (h' x) (hk x)⟩

theorem Bound.base : Bound (fun x : X => weight x) :=
  ⟨1, fun x => by simp⟩

theorem Bound.const (a : Nat) : Bound (fun _ : X => a) :=
  ⟨a, fun x => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (weight_min x) a)⟩

theorem Bound.add {c d : X → Nat} (h : Bound c) (g : Bound d) :
    Bound (fun x => c x + d x) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨m,hm⟩ := g
  refine ⟨k+m+1,fun x => ?_⟩
  have h₂ := weight_min x
  have h₁ : 0 < weight x := by omega
  have hc := Nat.le_trans (hk x) (Nat.pow_le_pow_right h₁ (show k ≤ k+m by omega))
  have hd := Nat.le_trans (hm x) (Nat.pow_le_pow_right h₁ (show m ≤ k+m by omega))
  have he := Nat.mul_le_mul_left (weight x ^ (k+m)) h₂
  simp only [Nat.pow_succ]
  omega

theorem Bound.mul {c d : X → Nat} (h : Bound c) (g : Bound d) :
    Bound (fun x => c x * d x) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨m,hm⟩ := g
  exact ⟨k+m, fun x => by rw [Nat.pow_add]; exact Nat.mul_le_mul (hk x) (hm x)⟩

theorem Bound.pow {c : X → Nat} (h : Bound c) (a : Nat) :
    Bound (fun x => c x ^ a) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k*a, fun x => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (hk x) a⟩

theorem Bound.comp {c : Y → Nat} {g : X → Y} (h : Bound c)
    (hg : Bound (fun x => weight (g x))) : Bound (fun x => c (g x)) := by
  obtain ⟨k,hk⟩ := h
  exact (hg.pow k).weaken (fun x => hk (g x))

theorem Bound.branch {c d : X → Nat} (p : X → Bool) (h : Bound c) (g : Bound d) :
    Bound (fun x => if p x then c x else d x) := by
  apply (h.add g).weaken
  intro x
  split <;> omega

/-- Every derivation has a fixed polynomial bound on its encoded output. -/
theorem Poly.growth {f : X → Y} (hf : Poly f) : Bound (fun x => weight (f x)) := by
  induction hf with
  | ident => exact Bound.base
  | fst | snd => exact Bound.base.weaken (fun x => by simp only [weight_pair]; omega)
  | pair _ _ h g => exact h.add g
  | comp _ _ h g => exact h.comp g
  | const s => exact Bound.const (weight s)
  | flag b => exact Bound.const (weight b)
  | branch _ _ _ _ h g =>
    apply (h.add g).weaken
    intro x
    simp only
    split <;> omega
  | eqB => exact Bound.const 2
  | size => exact Bound.base.weaken (fun x => by simp)
  | append | take | drop => exact Bound.base.weaken (fun x => by simp; omega)
  | smash =>
    apply ((Bound.base.mul Bound.base).add (Bound.const 2)).weaken
    intro x
    simp only [weight_bits, unary_length, weight_pair]
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _
  | loop _ _ _ _ h _ _ hc _ =>
    exact hc.weaken (fun x => Nat.add_le_add_right (h x _ (Nat.le_refl _)) 2)

theorem Poly.length_bound {f : Bits → Bits} (hf : Poly f) :
    ∃ k : Nat, ∀ x, (f x).length ≤ (x.length + 2) ^ k := by
  obtain ⟨k,hk⟩ := hf.growth
  refine ⟨k, fun x => ?_⟩
  have h := hk x
  simp only [weight_bits] at h
  omega

end

/-- Charge each evaluated call for its input, its output and its recursive
subcalls. The parameter c counts only the latter. -/
def work {X Y : Type} [Represent X] [Represent Y] (f : X → Y) (c : X → Nat) (x : X) :=
  weight x + weight (f x) + c x

/-- Sum the actual charges of the first i executed loop-body calls. -/
def iterWork {X : Type} [Represent X] (init : X → Bits) (step : X × Bits → Bits)
    (s : X × Bits → Nat) (x : X) : Nat → Nat
  | 0 => 0
  | i+1 => iterWork init step s x i + work step s (x, iterateBits step x (init x) i)

/-- The same syntax as Poly, with the total internal work as an extra index.
In a branch only one arm runs. We also charge one evaluation of the loop cap. -/
inductive Costed : {X Y : Type} → [Represent X] → [Represent Y] →
    (X → Y) → (X → Nat) → Prop where
  | ident {X} [Represent X] : Costed (fun x : X => x) (fun _ => 0)
  | fst {X Y} [Represent X] [Represent Y] : Costed (fun p : X × Y => p.1) (fun _ => 0)
  | snd {X Y} [Represent X] [Represent Y] : Costed (fun p : X × Y => p.2) (fun _ => 0)
  | pair {X Y Z} [Represent X] [Represent Y] [Represent Z]
      {f : X → Y} {g : X → Z} {c d} : Costed f c → Costed g d →
      Costed (fun x => (f x, g x)) (fun x => work f c x + work g d x)
  | comp {X Y Z} [Represent X] [Represent Y] [Represent Z]
      {f : Y → Z} {g : X → Y} {c d} : Costed f c → Costed g d →
      Costed (fun x => f (g x)) (fun x => work g d x + work f c (g x))
  | const {X} [Represent X] (s : Bits) : Costed (fun _ : X => s) (fun _ => 0)
  | flag {X} [Represent X] (b : Bool) : Costed (fun _ : X => b) (fun _ => 0)
  | branch {X Y} [Represent X] [Represent Y] {p : X → Bool} {f g : X → Y} {a c d} :
      Costed p a → Costed f c → Costed g d → Costed (fun x => if p x then f x else g x)
      (fun x => work p a x + (if p x then work f c x else work g d x))
  | eqB : Costed (fun p : Bits × Bits => decide (p.1 = p.2)) (fun _ => 0)
  | size : Costed (fun x : Bits => unary x.length) (fun _ => 0)
  | append : Costed (fun p : Bits × Bits => p.1 ++ p.2) (fun _ => 0)
  | take : Costed (fun p : Bits × Bits => p.2.take p.1.length) (fun _ => 0)
  | drop : Costed (fun p : Bits × Bits => p.2.drop p.1.length) (fun _ => 0)
  | smash : Costed (fun p : Bits × Bits => unary (p.1.length * p.2.length)) (fun _ => 0)
  | loop {X} [Represent X] {ticks init cap : X → Bits} {step : X × Bits → Bits} {a b c d} :
      Costed ticks a → Costed init b → Costed cap c → Costed step d →
      (∀ x i, i ≤ (ticks x).length →
        (iterateBits step x (init x) i).length ≤ (cap x).length) →
      Costed (fun x => iterateBits step x (init x) (ticks x).length)
        (fun x => work ticks a x + work init b x + work cap c x +
          iterWork init step d x (ticks x).length)

section

variable {X Y : Type} [Represent X] [Represent Y]

theorem Bound.work {f : X → Y} {c : X → Nat} (hc : Bound c) (hf : Poly f) :
    Bound (OWF.work f c) := (Bound.base.add hf.growth).add hc

private theorem iterWork_bound {ticks init cap : X → Bits} {step : X × Bits → Bits}
    {s : X × Bits → Nat} (ht : Poly ticks) (hc : Poly cap) (hs : Bound (work step s))
    (h : ∀ x i, i ≤ (ticks x).length →
      (iterateBits step x (init x) i).length ≤ (cap x).length) :
    Bound (fun x => iterWork init step s x (ticks x).length) := by
  obtain ⟨k,hk⟩ := hs
  have ht' : Bound (fun x => (ticks x).length) := ht.growth.weaken (fun x => by simp)
  have hbody := (Bound.base.add hc.growth).pow k
  apply (ht'.mul hbody).weaken
  intro x
  have h' : ∀ i, i ≤ (ticks x).length →
      iterWork init step s x i ≤ i * (weight x + weight (cap x)) ^ k := by
    intro i hi
    induction i with
    | zero => simp [iterWork]
    | succ i ih =>
      have hi' : i ≤ (ticks x).length := by omega
      rw [iterWork, Nat.succ_mul]
      apply Nat.add_le_add (ih hi')
      refine Nat.le_trans (hk _) (Nat.pow_le_pow_left ?_ k)
      simp only [weight_pair, weight_bits]
      have := h x i hi'
      omega
  exact h' _ (Nat.le_refl _)

private theorem Poly.costed {f : X → Y} (hf : Poly f) : ∃ c, Costed f c ∧ Bound c := by
  induction hf with
  | ident => exact ⟨_,.ident,Bound.const 0⟩
  | fst => exact ⟨_,.fst,Bound.const 0⟩
  | snd => exact ⟨_,.snd,Bound.const 0⟩
  | pair hf hg ih jh =>
    obtain ⟨_,c,hc⟩ := ih
    obtain ⟨_,d,hd⟩ := jh
    exact ⟨_,.pair c d,(hc.work hf).add (hd.work hg)⟩
  | comp hf hg ih jh =>
    obtain ⟨_,c,hc⟩ := ih
    obtain ⟨_,d,hd⟩ := jh
    exact ⟨_,.comp c d,(hd.work hg).add ((hc.work hf).comp hg.growth)⟩
  | const s => exact ⟨_,.const s,Bound.const 0⟩
  | flag b => exact ⟨_,.flag b,Bound.const 0⟩
  | branch hp hf hg ph ih jh =>
    obtain ⟨_,a,ha⟩ := ph
    obtain ⟨_,c,hc⟩ := ih
    obtain ⟨_,d,hd⟩ := jh
    exact ⟨_,.branch a c d,(ha.work hp).add (Bound.branch _ (hc.work hf) (hd.work hg))⟩
  | eqB => exact ⟨_,.eqB,Bound.const 0⟩
  | size => exact ⟨_,.size,Bound.const 0⟩
  | append => exact ⟨_,.append,Bound.const 0⟩
  | take => exact ⟨_,.take,Bound.const 0⟩
  | drop => exact ⟨_,.drop,Bound.const 0⟩
  | smash => exact ⟨_,.smash,Bound.const 0⟩
  | loop ht hi hc hs h th ih ch sh =>
    obtain ⟨_,t,ht'⟩ := th
    obtain ⟨_,i,hi'⟩ := ih
    obtain ⟨_,c,hc'⟩ := ch
    obtain ⟨_,s,hs'⟩ := sh
    exact ⟨_,.loop t i c s h,(((ht'.work ht).add (hi'.work hi)).add (hc'.work hc)).add
      (iterWork_bound ht hc (hs'.work hs) h)⟩

/-- One execution under the structural cost model has polynomial total charge. -/
theorem Poly.work_bound {f : X → Y} (hf : Poly f) :
    ∃ c, Costed f c ∧ ∃ k : Nat, ∀ x, work f c x ≤ weight x ^ k := by
  obtain ⟨c,hc,h⟩ := hf.costed
  exact ⟨c,hc,h.work hf⟩

end

end OWF
