import OWF.Basic

namespace OWF.TM

abbrev Cell := Option Bool

/-- A zipper on a two-way infinite tape. The current cell is at the
    start of right. Missing cells on either side are blank. -/
structure Tape where
  left : List Cell
  right : List Cell

def consCell (c : Cell) (xs : List Cell) : List Cell :=
  if c = none ∧ xs = [] then [] else c :: xs

def hd (xs : List Cell) : Cell := xs.head?.getD none

def Tape.read (t : Tape) := hd t.right

def Tape.write (t : Tape) (c : Cell) : Tape := ⟨t.left,consCell c t.right.tail⟩

def Tape.goRight (t : Tape) : Tape := ⟨consCell t.read t.left,t.right.tail⟩

def Tape.goLeft (t : Tape) : Tape := ⟨t.left.tail,consCell (hd t.left) t.right⟩

def word (x : Bits) : Tape := ⟨[],x.map some⟩

def decode : List Cell → Bits
  | [] => []
  | none :: _ => []
  | some b :: cs => b :: decode cs

/-- A finite program of single-head moves, writes and tests. One tape
    per instruction, with the addressed tape fixed in the control table. -/
inductive Op where
  | left (i k : Nat)
  | right (i k : Nat)
  | write (i : Nat) (c : Cell) (k : Nat)
  | test (i : Nat) (c : Cell) (yes no : Nat)
  | jump (k : Nat)
  | halt

abbrev Bank := Nat → Tape
abbrev Config := Nat × Bank
abbrev Machine := List Op

def put (s : Bank) (i : Nat) (v : Tape) : Bank := fun j => if j = i then v else s j

def act (o : Op) (p : Config) : Config :=
  let s := p.2
  match o with
  | .left i k => (k,put s i (s i).goLeft)
  | .right i k => (k,put s i (s i).goRight)
  | .write i c k => (k,put s i ((s i).write c))
  | .test i c a b => (if (s i).read = c then a else b,s)
  | .jump k => (k,s)
  | .halt => p

def fetch (M : Machine) (pc : Nat) := M[pc]?.getD Op.halt

def step (M : Machine) (p : Config) := act (fetch M p.1) p

def run (M : Machine) (p : Config) : Nat → Config
  | 0 => p
  | t+1 => step M (run M p t)

def start (x : Bits) : Config := (0, fun i => if i = 0 then word x else word [])

def halted (M : Machine) (p : Config) := fetch M p.1 = Op.halt

def output (p : Config) := decode (p.2 0).right

def Computes (f : Bits → Bits) : Prop :=
  ∃ M : Machine, ∃ k : Nat, ∀ x : Bits, ∃ t : Nat, t ≤ (x.length+2)^k ∧
    halted M (run M (start x) t) ∧ output (run M (start x) t) = f x

end OWF.TM
