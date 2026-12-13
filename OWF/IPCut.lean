import OWF.IPTalks

namespace OWF.IP

/-- Fixing the context on either side of an even-length substring,
    its two halves can jointly determine the answer with q bits. -/
def Cuts (q : Nat) (G : Bits → Bool) : Prop :=
  ∀ (u v : Bits) (n : Nat), ∃ F : Bits → Bits → Bool, Talks q F ∧
    ∀ a b : Bits, a.length = n → b.length = n → F a b = G (u ++ (a++b) ++ v)

end OWF.IP
