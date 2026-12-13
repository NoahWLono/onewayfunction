import OWF.ILSampler
import OWF.Difference

namespace OWF.BitGame

abbrev Event := Bits → Bool → Bool

def actual (g : Bits → Bits) (label : Bits → Bool) (n : Nat) (P : Event) :=
  W n (fun x => if P (g x) (label x) then 1 else 0)

def pretend (g : Bits → Bits) (n b : Nat) (A : Bits → Bits → Bool) (P : Event) :=
  W n (fun x => W b (fun r => if P (g x) (A (g x) r) then 1 else 0))

def close (g : Bits → Bits) (label : Bits → Bool) (n b : Nat)
    (A : Bits → Bits → Bool) (D : Nat) : Prop :=
  ∀ P : Event, D * (actual g label n P * 2^b) ≤
    D * pretend g n b A P + 2^n * 2^b

def Hard (g : Bits → Bits) (label : Bits → Bool) (d : Nat) : Prop :=
  ∀ A : Test, Poly A → ∀ l : Nat, ∃ M, ∀ N : Nat, M ≤ N →
    ¬close g label N (coins l N) (fun y r => A (unary N,y,r)) (N^d)

def view (f : Bits → Bits) (i : Nat) (x : Bits) := joinB (f x) (x.take i)

def family (f : Bits → Bits) (p : Bits × Bits) :=
  view f (Keys.index p.2.length p.1) p.2

def publicView (f : Bits → Bits) := Keys.packed (family f)

def secret (z : Bits) :=
  let n := Amp.base 0 z.length
  bit z (Keys.index n (fstB (z.drop n)))

/-- Use a simulator for the key obtained from the supplied prefix length. -/
def nextBit (A : Test) (N : Nat) (y r : Bits) :=
  A (unary N,joinB (codeAt (sndB y).length) y,r)

/-- Generate a continuation of length t from a supplied prefix. -/
def chain (B : Bits → Bits → Bool) (b : Nat) (y : Bits) (p r : Bits) : Nat → Bits
  | 0 => p
  | t+1 => chain B b y (p ++ [B (joinB y p) (r.take b)]) (r.drop b) t

end OWF.BitGame
