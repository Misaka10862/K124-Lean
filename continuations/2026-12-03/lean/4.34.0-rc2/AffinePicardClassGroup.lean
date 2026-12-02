import IntegerEtaleUnitsPicard
import StacksFrontier.AlgebraicGeometry.QuasiCoherent.AffineInvertiblePresentation
import StacksFrontier.AlgebraicGeometry.QuasiCoherent.AffineReconstruction
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.TildeTensorComparison
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerCoherence
import Mathlib.RingTheory.PicardGroup

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace K124
open scoped TensorProduct
variable (R : CommRingCat.{0})

private def tildeClass (M : ModuleCat.{0} R) [Module.Invertible R M] :
    Stacks.Picard.ofScheme (Spec R) :=
  (Spec R).picardClass (tilde M) (isInvertible_tilde R M)

private theorem tildeClass_congr {M N : ModuleCat.{0} R}
    [Module.Invertible R M] [Module.Invertible R N] (e : M ≃ₗ[R] N) :
    tildeClass R M = tildeClass R N :=
  ((Spec R).picardClass_eq_iff _ _ _ _).2 ⟨(tilde.functor R).mapIso e.toModuleIso⟩

private def affinePicClass (x : CommRing.Pic R) : Stacks.Picard.ofScheme (Spec R) :=
  tildeClass R (ModuleCat.of R x)

private theorem affinePicClass_bijective : Function.Bijective (affinePicClass R) := by
  constructor
  · intro a b h
    obtain ⟨φ⟩ := ((Spec R).picardClass_eq_iff _ _ _ _).1 h
    exact CommRing.Pic.ext_iff.mpr ⟨((tilde.functor R).preimageIso φ).toLinearEquiv⟩
  · intro x
    obtain ⟨L, hL, hclass⟩ := Stacks.SheafOfModules.exists_picardClass_eq
      (Spec R).presheaf (Spec R).ringCatIsSheaf x
    obtain ⟨M, hM, ⟨e⟩⟩ := exists_module_invertible_iso_tilde R L hL
    letI := hM
    refine ⟨CommRing.Pic.mk R M, ?_⟩
    exact (tildeClass_congr R (M := ModuleCat.of R (CommRing.Pic.mk R M)) (N := M)
      (CommRing.Pic.mk.linearEquiv R M)).trans (((Spec R).picardClass_eq_iff _ _ _ _).2 ⟨e⟩ |>.trans hclass)

private theorem affinePicClass_mul (a b : CommRing.Pic R) :
    affinePicClass R (a * b) = affinePicClass R a + affinePicClass R b := by
  let M := ModuleCat.of R a
  let N := ModuleCat.of R b
  let MN := ModuleCat.of R (M ⊗[R] N)
  have hmk : CommRing.Pic.mk R MN = a * b :=
    (CommRing.Pic.mk_tensor (R := R) (M := a) (N := b)).trans
      (congrArg₂ (· * ·) CommRing.Pic.mk_eq_self CommRing.Pic.mk_eq_self)
  obtain ⟨hlin⟩ := CommRing.Pic.mk_eq_iff.mp hmk
  let χ := TildeTensor.tildeTensorIso M N
  haveI : Stacks.SheafOfModules.IsInvertible (Spec R).presheaf (Spec R).ringCatIsSheaf (tilde MN) :=
    isInvertible_tilde R MN
  have ht := Stacks.SheafOfModules.isInvertible_of_iso (Spec R).presheaf (Spec R).ringCatIsSheaf χ
  calc
    _ = tildeClass R MN := tildeClass_congr R (M := ModuleCat.of R (a*b)) (N := MN) hlin.symm
    _ = (Spec R).picardClass (TildeTensor.tildeTensor M N) ht :=
      ((Spec R).picardClass_eq_iff _ _ _ _).2 ⟨χ⟩
    _ = _ := ((Spec R).picardClass_tensorSheaf (tilde M) (tilde N) _ _ ht).symm

/-- The algebraic and sheaf Picard groups of an affine spectrum, with their actual group laws. -/
def affineRingPicardEquiv : Additive (CommRing.Pic R) ≃+ Stacks.Picard.ofScheme (Spec R) where
  __ := Equiv.ofBijective (fun a : Additive (CommRing.Pic R) => affinePicClass R a.toMul)
    (affinePicClass_bijective R)
  map_add' a b := affinePicClass_mul R a.toMul b.toMul

/-- Étale H¹ of the actual K124 unit sheaf over an affine domain is its ideal class group. -/
def etaleUnitsH1AffineClassGroup [IsDomain R] :
    (etaleUnitsSheaf (Spec R)).H 1 ≃+ Additive (ClassGroup R) :=
  (etaleUnitsH1AddEquivPicard (Spec R)).trans
    ((affineRingPicardEquiv R).symm.trans (ClassGroup.equivPic R).toAdditive.symm)

#print axioms affineRingPicardEquiv
#print axioms etaleUnitsH1AffineClassGroup
end K124
