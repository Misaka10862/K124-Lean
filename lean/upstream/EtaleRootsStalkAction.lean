import RationalEtaleRootsPoint

/-! Galois acts on the roots-of-unity stalk through precomposition of geometric lifts. -/

namespace K124

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable (R Ω : Type) [CommRing R] [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
variable (m : ℕ)

private abbrev X := Spec (CommRingCat.of R)
private abbrev p := Scheme.pointSmallEtale
  (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))
private abbrev P := etaleRootsPresheaf (X R) (m + 1)
private abbrev V := (commRingRootsOfUnity (m + 1)).obj (CommRingCat.of Ω)

private theorem affineRootEvaluation_precomposed (σ : Ω ≃ₐ[R] Ω) (U : (X R).Etale)
    (x : (p R Ω).fiber.obj U) :
    affineRootEvaluation R Ω m U (affineGeometricPointMap R Ω σ ≫ x) =
      affineRootEvaluation R Ω m U x ≫
        (commRingRootsOfUnity (m + 1)).map (CommRingCat.ofHom σ.toRingHom) := by
  unfold affineRootEvaluation
  rw [← Functor.map_comp]
  congr 1
  change (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom =
    (x.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom) ≫ CommRingCat.ofHom σ.toRingHom
  rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc, Scheme.ΓSpecIso_naturality]

variable (hUnit : IsUnit (m + 1 : R))

/-- Transport the coefficient automorphism to the actual geometric stalk. -/
def affineRootsStalkAction (σ : Ω ≃ₐ[R] Ω) :
    (p R Ω).presheafFiber.obj (P R m) ⟶ (p R Ω).presheafFiber.obj (P R m) :=
  let e := affineRootModuleStalkEquiv R Ω m hUnit
  let A := (commRingRootsOfUnity (m + 1)).map (CommRingCat.ofHom σ.toRingHom)
  ModuleCat.ofHom (e.symm.toLinearMap.comp (A.hom.comp e.toLinearMap))

/-- The action on every germ is induced by precomposing the lift of the geometric point. -/
theorem affineRootsStalkAction_germ (σ : Ω ≃ₐ[R] Ω) (U : (X R).Etale)
    (x : (p R Ω).fiber.obj U) (z : (P R m).obj (op U)) :
    affineRootsStalkAction R Ω m hUnit σ ((p R Ω).toPresheafFiber U x (P R m) z) =
      (p R Ω).toPresheafFiber U (affineGeometricPointMap R Ω σ ≫ x) (P R m) z := by
  let e := affineRootModuleStalkEquiv R Ω m hUnit
  let A := (commRingRootsOfUnity (m + 1)).map (CommRingCat.ofHom σ.toRingHom)
  have hEval (y : (p R Ω).fiber.obj U) :
      e ((p R Ω).toPresheafFiber U y (P R m) z) = affineRootEvaluation R Ω m U y z :=
    congrArg (fun f : (P R m).obj (op U) ⟶ V Ω m => f z)
      (affineRootModuleStalkHom_germ R Ω m U y)
  apply e.injective
  change e (e.symm (A (e ((p R Ω).toPresheafFiber U x (P R m) z)))) =
    e ((p R Ω).toPresheafFiber U (affineGeometricPointMap R Ω σ ≫ x) (P R m) z)
  rw [e.apply_symm_apply, hEval, hEval, affineRootEvaluation_precomposed]
  rfl

theorem affineRootsStalkAction_in_coordinates (σ : Ω ≃ₐ[R] Ω)
    (t : ((p R Ω).presheafFiber (A := ModuleCat (ZMod (m + 1)))).obj (P R m)) :
    affineRootModuleStalkEquiv R Ω m hUnit (affineRootsStalkAction R Ω m hUnit σ t) =
      (commRingRootsOfUnity (m + 1)).map (CommRingCat.ofHom σ.toRingHom)
        (affineRootModuleStalkEquiv R Ω m hUnit t) := by
  exact (affineRootModuleStalkEquiv R Ω m hUnit).apply_symm_apply _

#print axioms affineRootsStalkAction_germ
#print axioms affineRootsStalkAction_in_coordinates

end

end K124
