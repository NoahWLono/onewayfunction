import OWF.BitEquiv
import OWF.BitBias

namespace OWF.DecisionGame
open BitGame

/-- Count correct classifications for a deterministic rule on the public view. -/
def score (g : Bits → Bits) (label : Bits → Bool) (n : Nat) (D : Bits → Bool) :=
  W n (fun x => if D (g x) = label x then 1 else 0)

/-- Count correct classifications over independent inputs and random tapes. -/
def played (g : Bits → Bits) (label : Bits → Bool) (n b : Nat) (A : Bits → Bits → Bool) :=
  W n (fun x => W b (fun r => if A (g x) r = label x then 1 else 0))

def competitive (g : Bits → Bits) (label : Bits → Bool) (n b : Nat)
    (A : Bits → Bits → Bool) (D : Nat) : Prop :=
  ∀ L : Bits → Bool, D * (score g label n L * 2^b) ≤
    D * played g label n b A + 2^n * 2^b

def Hard (g : Bits → Bits) (label : Bits → Bool) (d : Nat) : Prop :=
  ∀ A : Test, Poly A → ∀ l : Nat, ∃ M, ∀ N : Nat, M ≤ N →
    ¬competitive g label N (coins l N) (fun y r => A (unary N,y,r)) (N^d)

/-- The binary value of a word, most significant bit first. -/
def rank : Bits → Nat
  | [] => 0
  | b::bs => (if b then 2^bs.length else 0) + rank bs

def feature (g : Bits → Bits) (z : Bits) :=
  let n := Amp.base 0 z.length
  joinB (g (z.take n)) ((z.drop n).take n)

def target (label : Bits → Bool) (z : Bits) :=
  let n := Amp.base 0 z.length
  if bit z (3*n) then label (z.take n)
  else decide (rank ((z.drop n).take n) ≤ rank ((z.drop (2*n)).take n))

def wrong (s u a j : Nat) (v : Bool) :=
  if v then j*s-u*a else u*a-j*s

/-- Twice the excess classification error in the threshold experiment,
    with all denominators cleared. -/
def regret (g : Bits → Bits) (label : Bits → Bool) (n b : Nat)
    (A : Bits → Bits → Bool) :=
  ((support g n).map (fun y =>
     let xs := IL.fiber g n y
     W n (fun t => W b (fun r =>
       wrong xs.length (IL.count xs label) (2^n) (rank t) (A (joinB y t) r))))).sum

def fraction (A : Bits → Bits → Bool) (n : Nat) (y r : Bits) :=
  A (joinB y (r.take n)) (r.drop n)

def votes (A : Bits → Bool) (b : Nat) (r : Bits) : Nat → Nat
  | 0 => 0
  | t+1 => votes A b r t + if A (IL.block b t r) then 1 else 0

def majority (A : Bits → Bool) (b t : Nat) (r : Bits) :=
  decide (t ≤ 2 * votes A b r t)

end OWF.DecisionGame
