import UnitaryEvaluationSetupForms

/-! The signed orbit class of each stored seed has a real polynomial lift. -/

namespace K124.UnitaryPolynomial

open MvPolynomial
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

def storedSeedLift (r m : ℕ) (a : OrbitSeedData) (ha : a.allowed r (m + 1)) :
    fullBidegree ℂ (m + 1) :=
  let p := (signedOrbitBidegree r (m + 1) (a.toSeed r (m + 1) ha)).val
  ⟨p.val, diagonalBidegree_le_full r (m + 1) p.property⟩

theorem storedSeedLift_projection (r m : ℕ) (a : OrbitSeedData)
    (ha : a.allowed r (m + 1)) :
    contractionProjection ℂ 1 m (storedSeedLift r m a ha) =
      diagonalFullQuotientMap r m (signedOrbitClass r m (a.toSeed r (m + 1) ha)).val := by
  rfl

theorem storedSeedLift_real (r m : ℕ) (a : OrbitSeedData) (ha : a.allowed r (m + 1)) :
    MvPolynomial.map (starRingEnd ℂ) (storedSeedLift r m a ha).val =
      (storedSeedLift r m a ha).val := by
  let p := ∑ σ : Equiv.Perm (Fin 3),
    coordinateRepresentation ℂ r (m + 1) σ (a.toSeed r (m + 1) ha)
  change MvPolynomial.map (starRingEnd ℂ) (p.val - rename variableExchange p.val) =
    p.val - rename variableExchange p.val
  have hp : MvPolynomial.map (starRingEnd ℂ) p.val = p.val := by
    change MvPolynomial.map (starRingEnd ℂ) ((diagonalBidegree ℂ r (m + 1)).subtype
      (∑ σ : Equiv.Perm (Fin 3),
        coordinateRepresentation ℂ r (m + 1) σ (a.toSeed r (m + 1) ha))) =
      (diagonalBidegree ℂ r (m + 1)).subtype (∑ σ : Equiv.Perm (Fin 3),
        coordinateRepresentation ℂ r (m + 1) σ (a.toSeed r (m + 1) ha))
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro σ _
    change MvPolynomial.map (starRingEnd ℂ)
      (rename (coordinatePerm σ) (monomial a.exponent (1 : ℂ))) =
      rename (coordinatePerm σ) (monomial a.exponent (1 : ℂ))
    rw [MvPolynomial.map_rename, MvPolynomial.map_monomial, map_one]
  rw [map_sub, MvPolynomial.map_rename, hp]

#print axioms storedSeedLift_projection
#print axioms storedSeedLift_real

end

end K124.UnitaryPolynomial
