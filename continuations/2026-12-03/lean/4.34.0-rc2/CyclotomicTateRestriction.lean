import CyclotomicEtaleCover
import TateTraceUnit
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.FiniteEtaleTrace
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.UniversallyBoundedFinite

open AlgebraicGeometry CategoryTheory Polynomial
noncomputable section
namespace K124
abbrev integerCyclotomicProjection (ℓ : ℕ) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (ℓ : ℤ))
    (AdjoinRoot (cyclotomic ℓ (Localization.Away (ℓ : ℤ))))))

variable (ℓ : ℕ) [Fact ℓ.Prime]
instance integerCyclotomicProjection_isFinite : IsFinite (integerCyclotomicProjection ℓ) :=
  (primeCyclotomicSpec_finite_etale ℓ (isUnit_in_integerPrimeInvertedRing ℓ)).1
instance integerCyclotomicProjection_etale : Etale (integerCyclotomicProjection ℓ) :=
  (primeCyclotomicSpec_finite_etale ℓ (isUnit_in_integerPrimeInvertedRing ℓ)).2

instance integerCyclotomicProjection_rank :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (integerCyclotomicProjection ℓ) (ℓ - 1) := by
  let R := Localization.Away (ℓ : ℤ)
  letI : IsDomain R := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero : (ℓ : ℤ) ≠ 0))
  apply (Stacks.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff (ℓ - 1)).2
  have hdeg : (cyclotomic ℓ R).natDegree = ℓ - 1 :=
    (natDegree_cyclotomic ..).trans (Nat.totient_prime (Fact.out : ℓ.Prime))
  exact Module.IsFiniteLocallyFreeOfRank.of_basis
    ((AdjoinRoot.powerBasis' (cyclotomic.monic ℓ R)).basis.reindex (finCongr hdeg))

/-- Pulling back the actual weight-63 coefficient sheaf to the cyclotomic cover
is injective in cohomological degree two. -/
theorem integerEtaleH2Twist63_cyclotomicRestriction_injective :
    Function.Injective (Stacks.EtaleCohomology.etaleCohomologyPullback
      (integerCyclotomicProjection ℓ)
      (𝟙 ((Stacks.EtaleCohomology.smallEtalePullbackAb (integerCyclotomicProjection ℓ)).obj
        (etaleTateSheaf (integerPrimeInvertedSpec ℓ) ℓ 63))) 2) :=
  Stacks.EtaleCohomology.injective_etaleCohomologyPullback_of_isFiniteLocallyFreeOfRank
    (integerCyclotomicProjection ℓ) _ (d := ℓ - 1) (integerTate63_cyclotomicDegree_isIso ℓ) 2

#print axioms integerEtaleH2Twist63_cyclotomicRestriction_injective
end K124
