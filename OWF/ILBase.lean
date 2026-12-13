import OWF.KeyCriterion

namespace OWF.IL

def fiber (f : Bits → Bits) (n : Nat) (y : Bits) :=
  (words n).filter (fun x => decide (f x = y))

def total (xs : List Bits) (g : Bits → Nat) := (xs.map g).sum

def count (xs : List Bits) (p : Bits → Bool) := (xs.filter p).length

def hits (b : Nat) (A : Bits → Bits) (p : Bits → Bool) :=
  count (words b) (fun r => p (A r))

def valid (z : Bits) : Bool := !z.isEmpty

def positive (p : Bits → Bool) (z : Bits) : Bool := valid z && p z

/-- An output is retained exactly when it is nonempty. -/
def update (z prev : Bits) := if valid z then z else prev

def block (b j : Nat) (r : Bits) := (r.drop (b*j)).take b

/-- Conditionally replace an earlier result, using disjoint b-bit blocks. -/
def retry (b : Nat) (A : Bits → Bits) (prev r : Bits) : Nat → Bits
  | 0 => prev
  | j+1 => update (A (block b j r)) (retry b A prev r j)

/-- Increasing lengths of the hash. Later successes overwrite earlier ones. -/
def sweep (b t : Nat) (A : Nat → Bits → Bits) (r : Bits) : Nat → Bits
  | 0 => []
  | k+1 => retry b (A k) (sweep b t A r k) (block (b*t) k r) t

def seedLen (n : Nat) := n*(2*n)
def tapeLen (l n : Nat) := coins l (n^3)
def width (l n : Nat) := seedLen n + 2*n + tapeLen l n

/-- Public inputs followed by a matrix, a target hash, and random coins. -/
abbrev Recover := Bits × Bits × Bits × Bits × Bits × Bits → Bits

def call (B : Recover) (n k : Nat) (y h u r : Bits) :=
  B (unary n,unary k,y,h,u,r)

def single (B : Recover) (n : Nat) (y : Bits) (k : Nat) (r : Bits) :=
  call B n k y (r.take (seedLen n)) ((r.drop (seedLen n)).take k)
    ((r.drop (seedLen n)).drop (2*n))

end OWF.IL
