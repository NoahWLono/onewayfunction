import OWF.Exclusion
import OWF.TapeSecurity

namespace OWF.Rel
open Oracle

/-- Polynomial computations may alternate a query and a state update.
Both ordinary subroutines are fixed before the input length is known. -/
structure Code where
  clock : Nat
  query : Attack
  update : Attack

def Good (P : Code) := Poly P.query ∧ Poly P.update

def ask (P : Code) (x s : Bits) : Bits :=
  (P.query (x,s,[])).take (coins P.clock x.length)

def move (P : Code) (x s a : Bits) : Bits :=
  (P.update (x,s,a)).take (coins P.clock x.length)

def loop (P : Code) (F : Table) (x s : Bits) : Nat → Bits
  | 0 => s
  | t+1 => loop P F x (move P x s (F (ask P x s))) t

def eval (P : Code) (F : Table) (x : Bits) :=
  loop P F x [] (coins P.clock x.length)

def Efficient (F : Table) (f : Bits → Bits) :=
  ∃ P : Code, Good P ∧ eval P F = f

def Attacks (F : Table) (A : Attack) : Prop :=
  ∃ a : Bits → Bits, Efficient F a ∧ ∀ u y r, a (Univ.request u y r) = A (u,y,r)

def Secure (F : Table) (f : Bits → Bits) : Prop :=
  ∀ A : Attack, Attacks F A → ∀ k d : Nat, ∃ N, ∀ n : Nat, N ≤ n →
    n^d * anySuccesses f A k n < trials k n

def ExistsOWF (F : Table) : Prop := ∃ f, Efficient F f ∧ Secure F f

def Doubles (F : Table) : Prop := ∀ x : Bits, (F x).length = x.length + x.length

/-- This enumeration also contains extra programs. The query bound
is enforced syntactically even on these extra programs. -/
def code (i : Nat) : Code :=
  ⟨(unpack i).1,attackAt (unpack (unpack i).2).1,attackAt (unpack (unpack i).2).2⟩

theorem complete {P : Code} (hp : Good P) : ∃ i, code i = P := by
  obtain ⟨i,hi⟩ := attackAt_complete _ hp.1
  obtain ⟨j,hj⟩ := attackAt_complete _ hp.2
  exact ⟨pack P.clock (pack i j),by simp [code,hi,hj]⟩

theorem horizon (P : Code) (x : Bits) {F G : Table} {m : Nat}
    (hh : coins P.clock x.length < m) (ha : Agrees m F G) : eval P F x = eval P G x := by
  suffices h : ∀ n s, loop P F x s n = loop P G x s n from h _ _
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    have hs : (ask P x s).length < m := by simp [ask]; omega
    rw [loop,loop,ha _ hs,ih]

end OWF.Rel
