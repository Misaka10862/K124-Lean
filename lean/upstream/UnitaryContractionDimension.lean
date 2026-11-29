import NegativeInvariantExact
import UnitaryBidegreePolynomial

/-! Reduction of the contraction quotient dimension to its two bidegrees. -/

namespace K124.UnitaryPolynomial

variable {F G : Type*} [Field F] [CharZero F] [Group G] [Fintype G]

/-- For compatible actions, the fixed negative dimension of the actual
contraction quotient is the difference of the two bidegree dimensions. -/
theorem finrankFixedNegativeContractionQuotient (r m : ℕ)
    (rA : G →* diagonalBidegree F r m ≃ₗ[F] diagonalBidegree F r m)
    (rB : G →* diagonalBidegree F r (m + 1) ≃ₗ[F] diagonalBidegree F r (m + 1))
    (rQ : G →* contractionQuotient F r m ≃ₗ[F] contractionQuotient F r m)
    (JA : diagonalBidegree F r m →ₗ[F] diagonalBidegree F r m)
    (JB : diagonalBidegree F r (m + 1) →ₗ[F] diagonalBidegree F r (m + 1))
    (JQ : contractionQuotient F r m →ₗ[F] contractionQuotient F r m)
    (hFG : ∀ g a, contractionMap F r m (rA g a) = rB g (contractionMap F r m a))
    (hFJ : ∀ a, contractionMap F r m (JA a) = JB (contractionMap F r m a))
    (hQG : ∀ g b, (LinearMap.range (contractionMap F r m)).mkQ (rB g b) =
      rQ g ((LinearMap.range (contractionMap F r m)).mkQ b))
    (hQJ : ∀ b, (LinearMap.range (contractionMap F r m)).mkQ (JB b) =
      JQ ((LinearMap.range (contractionMap F r m)).mkQ b))
    (hInv : ∀ b, JB (JB b) = b)
    (hStable : ∀ b, (∀ g, rB g b = b) → ∀ g, rB g (JB b) = JB b) :
    Module.finrank F (fixedNegative rQ JQ) =
      Module.finrank F (fixedNegative rB JB) - Module.finrank F (fixedNegative rA JA) := by
  let f := contractionMap F r m
  let q := (LinearMap.range f).mkQ
  have hsurj : Function.Surjective q :=
    LinearMap.range_eq_top.mp (Submodule.range_mkQ (LinearMap.range f))
  have hExact : LinearMap.range f = LinearMap.ker q :=
    (Submodule.ker_mkQ (LinearMap.range f)).symm
  have h := finrankFixedNegativeOfExact rA rB rQ JA JB JQ f q
    (contractionMap_injective F r m) hsurj hExact hFG hFJ hQG hQJ hInv hStable
  exact Nat.eq_sub_of_add_eq h

#print axioms finrankFixedNegativeContractionQuotient

end K124.UnitaryPolynomial
