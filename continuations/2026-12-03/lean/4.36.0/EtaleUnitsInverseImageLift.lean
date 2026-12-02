import StacksHighPullback
import PullbackLiftAdjunction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Sheaves.UniverseLift
open Stacks.Kummer Stacks.EtaleCohomology EtaleCohomology
noncomputable section
universe u
namespace K124.Native436
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
set_option linter.unusedTactic false
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

abbrev raiseCoeffs (X : Scheme.{u}) := uliftSheafFunctor.{u+1,u} X.smallEtaleTopology
abbrev smallInt (X : Scheme.{u}) :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
abbrev bigInt (X : Scheme.{u}) :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} ℤ))
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Mate of the direct-image square for the two actual coefficient universes. -/
def inverseImageLift :
    raiseCoeffs Y ⋙ etaleAbelianInverseImage.{u,0} f ⟶ etaleAbelianPullback f ⋙ raiseCoeffs X :=
  PullbackLift.comparison (etaleAbelianPullbackPushforwardAdjunction f)
    (etaleAbelianInverseImageDirectImageAdj.{u,0} f) (directImageLift f)

instance inverseImageLift_int_isIso : IsIso ((inverseImageLift f).app (smallInt Y)) := by
  let Q := etaleAbelianInverseImage.{u,0} f
  let i : Q.obj ((raiseCoeffs Y).obj (smallInt Y)) ≅ (raiseCoeffs X).obj (smallInt X) :=
    Q.mapIso (uliftSheafFunctorConstantIntIso.{u+1,u} Y.smallEtaleTopology) ≪≫
      (etaleAbelianInverseImageConstantIso.{u,0} f).app (AddCommGrpCat.of (ULift.{u+1} ℤ)) ≪≫
      (uliftSheafFunctorConstantIntIso.{u+1,u} X.smallEtaleTopology).symm
  exact PullbackLift.isIso_comparisonApp_of_iso _ _ (directImageLift f)
    (fullyFaithfulUliftSheafFunctor.{u+1,u} Y.smallEtaleTopology)
    (fullyFaithfulUliftSheafFunctor.{u+1,u} X.smallEtaleTopology) (smallInt Y) i

/-- The mate carries the low-universe pullback on units to the original
Stacks inverse-image comparison, including the coefficient map. -/
theorem inverseImageLift_units :
    (inverseImageLift f).app (etaleMultiplicativeGroupSheaf Y) ≫
      (raiseCoeffs X).map (etaleMultiplicativeGroupPullback f) =
        multiplicativeInverseImageComparison f := by
  let a := etaleAbelianPullbackPushforwardAdjunction f
  let b := etaleAbelianInverseImageDirectImageAdj.{u,0} f
  let U := raiseCoeffs Y
  let hU := fullyFaithfulUliftSheafFunctor.{u+1,u} Y.smallEtaleTopology
  let A := etaleMultiplicativeGroupSheaf Y
  let B := etaleMultiplicativeGroupSheaf X
  let e := directImageLift f
  change (PullbackLift.comparison a b e).app A ≫ (raiseCoeffs X).map _ = _
  rw [← PullbackLift.liftedHom_apply a b e hU A B (etaleMultiplicativeGroupPullback f)]
  apply (b.homEquiv _ _).injective
  change (b.homEquiv _ _) ((b.homEquiv _ _).symm
    (U.map (a.homEquiv A B (etaleMultiplicativeGroupPullback f)) ≫ e.hom.app B)) =
      b.homEquiv _ _ (multiplicativeInverseImageComparison f)
  rw [Equiv.apply_symm_apply]
  change U.map ((etaleAbelianPullbackPushforwardAdjunction f).homEquiv _ _ _) ≫ e.hom.app B =
    (etaleAbelianInverseImageDirectImageAdj.{u,0} f).homEquiv _ _ _
  rw [etaleMultiplicativeGroupPullback_adjunct]
  calc
    _ = multiplicativeDirectImageComparison.{u,0} f := by ext V x; rfl
    _ = _ := (multiplicativeInverseImageComparison_transpose f).symm

#print axioms inverseImageLift_int_isIso
#print axioms inverseImageLift_units
end K124.Native436
