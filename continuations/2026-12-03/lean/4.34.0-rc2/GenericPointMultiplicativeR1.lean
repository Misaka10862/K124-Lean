import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MultiplicativeGroupEtaleOverField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.MultiplicativeGroupGaloisModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.GenericPointDirectImage
import CyclotomicIntegerCoverSplit
import CyclotomicCoverConstantRoots

noncomputable section
namespace K124
open AlgebraicGeometry CategoryTheory Limits Stacks.EtaleCohomology
attribute [local instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

/-- Fibrewise Hilbert 90 kills R¹ of the actual direct image from the spectrum of a field. -/
theorem isZero_R1_fieldGm {K : Type} [Field K] {X : Scheme.{0}} (j : Spec (.of K) ⟶ X) :
    IsZero (((etaleAbelianDirectImage.{0,1} j).rightDerived 1).obj
      (Stacks.Kummer.multiplicativeSheaf.{0,1} (Spec (.of K)))) := by
  exact isZero_rightDerived_etaleAbelianDirectImage_multiplicativeSheaf_of_field K j 1 (by decide)
    (fun L _ _ _ _ => AlgebraicGeometry.subsingleton_sheafH_multiplicativeSheaf_one L)

theorem isZero_R1_cyclotomicGenericPoint (ℓ : ℕ) [Fact ℓ.Prime] :
    let X := integralRootCover ℓ
    letI : IsDomain (primeCyclotomicAlgebra (R := Localization.Away (ℓ : ℤ)) ℓ) :=
      primeIntegerCyclotomicCover_isDomain ℓ
    IsZero (((genericPointDirectImage.{0,1} X).rightDerived 1).obj
      (Stacks.Kummer.multiplicativeSheaf.{0,1} (Spec X.functionField))) := by
  let : IsDomain (primeCyclotomicAlgebra (R := Localization.Away (ℓ : ℤ)) ℓ) :=
    primeIntegerCyclotomicCover_isDomain ℓ
  exact isZero_R1_fieldGm (genericPointInclusion (integralRootCover ℓ))

#print axioms isZero_R1_fieldGm
#print axioms isZero_R1_cyclotomicGenericPoint
end K124
end
