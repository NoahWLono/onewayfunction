import OWF.Agreement
import OWF.Enumeration
import OWF.Threshold

namespace OWF

/-- A concrete, terminating, computationally expensive diagonal construction. -/
def hardMap := Diagonal.diagonal attackPairAt

theorem hardMap_secure : Secure hardMap :=
  Diagonal.secure_of_cover attackPairAt_complete

theorem hardMap_not_poly : ¬ Poly hardMap :=
  fun hp => involution_not_oneWay (Diagonal.self_inverse attackPairAt) ⟨hp,hardMap_secure⟩

theorem hardMap_unpredictable (A : Attack) (ha : Poly A) (k d : Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → n ^ d * agreement hardMap A k n < trials k n :=
  hardMap_secure.negligible_agreement (Diagonal.diagonal_length attackPairAt)
    (Diagonal.self_inverse attackPairAt) A ha k d

/-- Neither condition alone resolves the conjunction on one function. -/
theorem two_boundaries :
    (Poly diff ∧ ¬ Secure diff) ∧ (Secure hardMap ∧ ¬ Poly hardMap) :=
  ⟨⟨poly_diff, fun h => diff_not_oneWay ⟨poly_diff,h⟩⟩,
    hardMap_secure, hardMap_not_poly⟩

end OWF
