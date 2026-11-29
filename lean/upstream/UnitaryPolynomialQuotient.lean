import UnitaryBidegreeSymmetries
import UnitaryContractionDimension

/-! The induced polynomial actions on the contraction quotient and its dimension formula. -/

namespace K124.UnitaryPolynomial

open MvPolynomial

noncomputable section

variable (F : Type*) [CommRing F] (r m : ℕ)

private abbrev contractionRange :=
  LinearMap.range (contractionMap F r m)

/-- Projection from the bidegree submodule onto the contraction quotient. -/
abbrev contractionProjection : diagonalBidegree F r (m + 1) →ₗ[F] contractionQuotient F r m :=
  (contractionRange F r m).mkQ

private theorem contractionProjectionSurjective :
    Function.Surjective (contractionProjection F r m) :=
  LinearMap.range_eq_top.mp (Submodule.range_mkQ _)

private def quotientPermute (σ : Equiv.Perm (Fin 3)) :
    contractionQuotient F r m →ₗ[F] contractionQuotient F r m :=
  (contractionRange F r m).mapQ (contractionRange F r m)
    (coordinateRepresentation F r (m + 1) σ).toLinearMap (by
      rintro _ ⟨p, rfl⟩
      exact ⟨coordinateRepresentation F r m σ p, contraction_equivariant F r m σ p⟩)

private theorem quotientPermuteOne (x : contractionQuotient F r m) :
    quotientPermute F r m 1 x = x := by
  obtain ⟨p, rfl⟩ := contractionProjectionSurjective F r m x
  change contractionProjection F r m (coordinateRepresentation F r (m + 1) 1 p) =
    contractionProjection F r m p
  rw [map_one] <;> rfl

private theorem quotientPermuteMul (σ τ : Equiv.Perm (Fin 3))
    (x : contractionQuotient F r m) :
    quotientPermute F r m (σ * τ) x = quotientPermute F r m σ (quotientPermute F r m τ x) := by
  obtain ⟨p, rfl⟩ := contractionProjectionSurjective F r m x
  change contractionProjection F r m (coordinateRepresentation F r (m + 1) (σ * τ) p) =
    contractionProjection F r m (coordinateRepresentation F r (m + 1) σ
      (coordinateRepresentation F r (m + 1) τ p))
  rw [map_mul, LinearEquiv.mul_apply]

/-- The action on the actual contraction quotient is induced by coordinate permutation. -/
def coordinateQuotientRepresentation :
    Equiv.Perm (Fin 3) →* contractionQuotient F r m ≃ₗ[F] contractionQuotient F r m where
  toFun σ := LinearEquiv.ofBijective (quotientPermute F r m σ) (by
    have h : Function.LeftInverse (quotientPermute F r m σ⁻¹) (quotientPermute F r m σ) := by
      intro x
      rw [← quotientPermuteMul, inv_mul_cancel]
      exact quotientPermuteOne F r m x
    refine ⟨h.injective, fun x => ⟨quotientPermute F r m σ⁻¹ x, ?_⟩⟩
    rw [← quotientPermuteMul, mul_inv_cancel]
    exact quotientPermuteOne F r m x)
  map_one' := LinearEquiv.ext (quotientPermuteOne F r m)
  map_mul' σ τ := LinearEquiv.ext (quotientPermuteMul F r m σ τ)

/-- Interchanging vector and covector variables descends through the contraction relation. -/
def exchangeQuotient : contractionQuotient F r m →ₗ[F] contractionQuotient F r m :=
  (contractionRange F r m).mapQ (contractionRange F r m)
    (exchangeBidegree F r (m + 1)) (by
      rintro _ ⟨p, rfl⟩
      exact ⟨exchangeBidegree F r m p, contraction_commutes_exchange F r m p⟩)

theorem exchangeQuotient_involutive (x : contractionQuotient F r m) :
    exchangeQuotient F r m (exchangeQuotient F r m x) = x := by
  obtain ⟨p, rfl⟩ := contractionProjectionSurjective F r m x
  change contractionProjection F r m (exchangeBidegree F r (m + 1)
    (exchangeBidegree F r (m + 1) p)) = contractionProjection F r m p
  rw [exchangeBidegree_involutive]

private theorem exponentRenameSurjective (e : Variables ≃ Variables) :
    Function.Surjective (Finsupp.mapDomain e : Exponent → Exponent) := by
  intro d
  refine ⟨d.mapDomain e.symm, ?_⟩
  rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]

/-- In monomial coordinates, fixed negative vectors are constant on the
permutation orbits and change sign under exchange of the two blocks. -/
theorem mem_fixedNegative_iff_coeff (F : Type*) [Field F] (r m : ℕ)
    (p : diagonalBidegree F r m) :
    p ∈ fixedNegative (coordinateRepresentation F r m) (exchangeBidegree F r m) ↔
    (∀ σ : Equiv.Perm (Fin 3), ∀ d : Exponent,
      coeff (d.mapDomain (coordinatePerm σ)) p.val = coeff d p.val) ∧
    (∀ d : Exponent, coeff (d.mapDomain variableExchange) p.val = -coeff d p.val) := by
  change ((∀ σ : Equiv.Perm (Fin 3), coordinateRepresentation F r m σ p = p) ∧
    exchangeBidegree F r m p = -p) ↔ _
  constructor
  · rintro ⟨hG, hJ⟩
    refine ⟨fun σ d => ?_, fun d => ?_⟩
    · simpa only [hG σ] using coeff_coordinateRepresentation F r m σ p d
    · have h := coeff_exchangeBidegree F r m p d
      rw [hJ] at h
      change coeff (d.mapDomain variableExchange) (-p.val) = coeff d p.val at h
      rw [coeff_neg] at h
      simpa only [neg_neg] using congrArg Neg.neg h
  · rintro ⟨hG, hJ⟩
    refine ⟨fun σ => ?_, ?_⟩
    · apply Subtype.ext
      apply MvPolynomial.ext
      intro d
      obtain ⟨d', rfl⟩ := exponentRenameSurjective (coordinatePerm σ) d
      rw [coeff_coordinateRepresentation, hG σ d']
    · apply Subtype.ext
      apply MvPolynomial.ext
      intro d
      obtain ⟨d', rfl⟩ := exponentRenameSurjective variableExchange d
      change coeff (d'.mapDomain variableExchange) (exchangeBidegree F r m p).val =
        coeff (d'.mapDomain variableExchange) (-p.val)
      rw [coeff_exchangeBidegree, coeff_neg, hJ d', neg_neg]

/-- In the actual contraction quotient, the fixed negative dimension is the
difference of the fixed negative dimensions of the two bidegree spaces. -/
theorem finrankNegativePolynomialQuotient (F : Type*) [Field F] [CharZero F] (r m : ℕ) :
    Module.finrank F (fixedNegative (coordinateQuotientRepresentation F r m)
      (exchangeQuotient F r m)) =
    Module.finrank F (fixedNegative (coordinateRepresentation F r (m + 1))
      (exchangeBidegree F r (m + 1))) -
    Module.finrank F (fixedNegative (coordinateRepresentation F r m) (exchangeBidegree F r m)) := by
  apply finrankFixedNegativeContractionQuotient r m
    (coordinateRepresentation F r m) (coordinateRepresentation F r (m + 1))
    (coordinateQuotientRepresentation F r m) (exchangeBidegree F r m)
    (exchangeBidegree F r (m + 1)) (exchangeQuotient F r m)
  · exact contraction_equivariant F r m
  · exact contraction_commutes_exchange F r m
  · intro σ p; rfl
  · intro p; rfl
  · exact exchangeBidegree_involutive F r (m + 1)
  · intro p h σ
    rw [← exchange_commutes_with_coordinates F r (m + 1), h σ]

#print axioms coordinateQuotientRepresentation
#print axioms exchangeQuotient_involutive
#print axioms mem_fixedNegative_iff_coeff
#print axioms finrankNegativePolynomialQuotient

end

end K124.UnitaryPolynomial
