import AffinePicardClassGroup
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace K124
open scoped TensorProduct

/-- The affine Picard group identification respects actual pullback along a
map of affine schemes; on modules the corresponding operation is extension of scalars. -/
theorem affineRingPicardEquiv_naturality {R S : CommRingCat.{0}} (f : R ⟶ S) (a : CommRing.Pic R) :
    Stacks.Picard.schemePullbackClassHom (Spec.map f) (affineRingPicardEquiv R (Additive.ofMul a)) =
    affineRingPicardEquiv S (Additive.ofMul (CommRing.Pic.mapRingHom f.hom a)) := by
  letI : Algebra R S := f.hom.toAlgebra
  let M := ModuleCat.of R a
  let P := Spec.map f
  let ht := isInvertible_tilde R M
  change Stacks.Picard.pullbackClass P.toLRSHom.toShHom
    ((Spec R).picardClass (tilde M) ht) = _
  have h := Stacks.Picard.pullbackClass_classOf P.toLRSHom.toShHom (tilde M) ht
  apply h.trans
  apply ((Spec S).picardClass_eq_iff _ _ _ _).2
  let e := (pullbackTildeIso R S f).app M
  refine ⟨e ≪≫ (tilde.functor S).mapIso ?_⟩
  exact (CommRing.Pic.mk.linearEquiv S (S ⊗[R] a)).symm.toModuleIso

#print axioms affineRingPicardEquiv_naturality
end K124
