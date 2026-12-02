import EtaleUnitsInverseImageLift
import ExtRestrictionNormalization

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open Stacks.Sheaves.UniverseLift Stacks.EtaleCohomology EtaleCohomology
noncomputable section
universe u
namespace K124.Native436
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] preservesInjectives preservesFiniteColimits_uliftSheafFunctor
abbrev SmallCoeff (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}
abbrev LargeCoeff (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u+1}
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The normalizing iso for changing the universe of the constant integer sheaf. -/
abbrev raiseInt (Y : Scheme.{u}) : bigInt Y ≅ (raiseCoeffs Y).obj (smallInt Y) :=
  (uliftSheafFunctorConstantIntIso.{u+1,u} Y.smallEtaleTopology).symm
abbrev pullBigInt : bigInt X ≅ (etaleAbelianInverseImage.{u,0} f).obj (bigInt Y) :=
  ((etaleAbelianInverseImageConstantIso.{u,0} f).app (AddCommGrpCat.of (ULift.{u+1} ℤ))).symm
abbrev pullSmallInt : smallInt X ≅ (etaleAbelianPullback f).obj (smallInt Y) :=
  ((etaleAbelianPullbackConstantIso f).app (AddCommGrpCat.of (ULift.{u} ℤ))).symm

theorem raisedClass_apply (A : SmallCoeff Y) (n : ℕ) (x : Sheaf.H.{u} A n) :
    smallEtaleHUlift Y A n x = (Ext.mk₀ (raiseInt Y).hom).comp (x.mapExactFunctor (raiseCoeffs Y)) (zero_add n) :=
  sheafHUliftAddEquiv_apply.{u,u+1} Y.smallEtaleTopology A n x

def bigCoeffPull {C : LargeCoeff Y} {D : LargeCoeff X}
    (ψ : (etaleAbelianInverseImage.{u,0} f).obj C ⟶ D) (n : ℕ) :
    Sheaf.H.{u+1} C n →+ Sheaf.H.{u+1} D n :=
  (Sheaf.H.map ψ n).comp (etaleCohomologyRestrictionMap.{u,0,u+1} f C n)

theorem bigCoeffPull_apply {C : LargeCoeff Y} {D : LargeCoeff X}
    (ψ : (etaleAbelianInverseImage.{u,0} f).obj C ⟶ D) (n : ℕ) (x : Sheaf.H.{u+1} C n) :
    bigCoeffPull f ψ n x = ((Ext.mk₀ (pullBigInt f).hom).comp (x.mapExactFunctor
      (etaleAbelianInverseImage.{u,0} f)) (zero_add n)).comp (Ext.mk₀ ψ) (add_zero n) := rfl

theorem stripBigPull {A : SmallCoeff Y} {D : LargeCoeff X}
    (ψ : (etaleAbelianInverseImage.{u,0} f).obj ((raiseCoeffs Y).obj A) ⟶ D)
    (n : ℕ) (x : Sheaf.H.{u} A n) (h : bigCoeffPull f ψ n (smallEtaleHUlift Y A n x) = 0) :
    (x.mapExactFunctor (raiseCoeffs Y ⋙ etaleAbelianInverseImage.{u,0} f)).comp (Ext.mk₀ ψ) (add_zero n) = 0 := by
  rw [bigCoeffPull_apply, raisedClass_apply] at h
  exact PullbackLift.raw_zero_of_twice_normalized (raiseCoeffs Y) (etaleAbelianInverseImage.{u,0} f)
    (raiseInt Y) (pullBigInt f) ψ x h

theorem reflectRaisedExt {A : SmallCoeff Y} {B : SmallCoeff X}
    (φ : (etaleAbelianPullback f).obj A ⟶ B) (n : ℕ) (x : Sheaf.H.{u} A n)
    (h : (x.mapExactFunctor (etaleAbelianPullback f ⋙ raiseCoeffs X)).comp
      (Ext.mk₀ ((raiseCoeffs X).map φ)) (add_zero n) = 0) :
    (x.mapExactFunctor (etaleAbelianPullback f)).comp (Ext.mk₀ φ) (add_zero n) = 0 := by
  apply (bijective_mapExtAddHom_uliftSheafFunctor.{u,u+1} X.smallEtaleTopology
    ((etaleAbelianPullback f).obj (smallInt Y)) B n).injective
  rw [map_zero, Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  simpa only [Ext.comp_mapExactFunctor x (etaleAbelianPullback f) (raiseCoeffs X)] using h

theorem compareCoeffPullKernel {A : SmallCoeff Y} {B : SmallCoeff X}
    (φ : (etaleAbelianPullback f).obj A ⟶ B) (n : ℕ) (x : Sheaf.H.{u} A n)
    (h : bigCoeffPull f ((inverseImageLift f).app A ≫ (raiseCoeffs X).map φ) n
      (smallEtaleHUlift Y A n x) = 0) :
    Sheaf.H.map φ n (etaleAbelianCohomologyPullbackMap f A n x) = 0 := by
  have h₁ := stripBigPull f _ n x h
  have h₂ := PullbackLift.restrict_eq_zero_of_mate (inverseImageLift f) ((raiseCoeffs X).map φ) x h₁
  exact (PullbackLift.normalized_zero_iff (pullSmallInt f) (x.mapExactFunctor (etaleAbelianPullback f)) φ).mpr
    (reflectRaisedExt f φ n x h₂)

#print axioms stripBigPull
#print axioms reflectRaisedExt
#print axioms compareCoeffPullKernel
end K124.Native436
