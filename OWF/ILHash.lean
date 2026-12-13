import OWF.ILBase
import OWF.LinearHash

namespace OWF.IL

def digest (n k : Nat) (h x : Bits) := hash n k (h.take (n*k)) x

def Sound (f : Bits → Bits) (B : Recover) : Prop :=
  ∀ (n k : Nat) (y h u r : Bits), valid (call B n k y h u r) = true →
    let z := call B n k y h u r
    z.length = n ∧ f z = y ∧ digest n k h z = u

def mass (l n : Nat) := 2^(seedLen n) * 2^(tapeLen l n)

def error (f : Bits → Bits) (B : Recover) (l n k : Nat) (x : Bits) :=
  W (seedLen n) (fun h => W (tapeLen l n) (fun r =>
    if valid (call B n k (f x) h (digest n k h x) r) then 0 else 1))

def loss (f : Bits → Bits) (B : Recover) (l n k : Nat) (x : Bits) :=
  W (seedLen n) (fun h => W (tapeLen l n) (fun r =>
    if call B n k (f x) h (digest n k h x) r = x then 0 else 1))

end OWF.IL
