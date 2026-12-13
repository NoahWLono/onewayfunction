import OWF.Poly
namespace OWF

abbrev Test := Bits × Bits × Bits → Bool
abbrev Attack := Bits × Bits × Bits → Bits

def wins (f : Bits → Bits) (A : Attack) (n : Nat) (r y : Bits) : Bool :=
  let z := A (unary n, y, r)
  decide (z.length = n ∧ f z = y)

def coins (k n : Nat) := (n + 2) ^ k

def hits (f : Bits → Bits) (A : Attack) (n : Nat) (r : Bits) :=
  ((words n).filter (fun x => wins f A n r (f x))).length

def successes (f : Bits → Bits) (A : Attack) (k n : Nat) :=
  ((words (coins k n)).map (hits f A n)).sum

def trials (k n : Nat) := 2 ^ (coins k n) * 2 ^ n

def Secure (f : Bits → Bits) : Prop :=
  ∀ A : Attack, Poly A → ∀ k d : Nat, ∃ N, ∀ n : Nat, N ≤ n →
    n ^ d * successes f A k n < trials k n

def OneWay (f : Bits → Bits) : Prop := Poly f ∧ Secure f
def ExistsOWF : Prop := ∃ f, OneWay f
end OWF
