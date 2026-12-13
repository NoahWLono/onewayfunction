import OWF.ILBase

namespace OWF.IL

/-- A test inspects the public output together with a proposed preimage. -/
abbrev Event := Bits → Bits → Bool

def real (f : Bits → Bits) (n : Nat) (P : Event) :=
  W n (fun x => if P (f x) x then 1 else 0)

def sampled (f : Bits → Bits) (A : Attack) (k n : Nat) (P : Event) :=
  W n (fun x => hits (coins k n) (fun r => A (unary n,f x,r)) (P (f x)))

/-- Total variation below 1/n^d. Complementation of events gives the
    opposite inequality. The predicate need not be computable. -/
def Close (f : Bits → Bits) (A : Attack) (k n d : Nat) : Prop :=
  ∀ P : Event, n^d * sampled f A k n P <
    n^d * (real f n P * 2^(coins k n)) + trials k n

/-- A common inverse-polynomial gap against every efficient sampler. -/
def Far (f : Bits → Bits) (d : Nat) : Prop :=
  ∀ A : Attack, Poly A → ∀ k : Nat, ∃ N, ∀ n : Nat, N ≤ n → ¬Close f A k n d

end OWF.IL
