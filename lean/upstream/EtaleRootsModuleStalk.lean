import EtaleAffineRootsStalk
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-! Evaluation of the geometric stalk of the actual étale roots module. -/

namespace K124

open AlgebraicGeometry CategoryTheory Opposite Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable (R Ω : Type) [CommRing R] [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
variable (n : ℕ)

private abbrev Base := Spec (CommRingCat.of R)
private abbrev rootPoint := Scheme.pointSmallEtale
  (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))
private abbrev rootPresheaf := etaleRootsPresheaf (Base R) (n + 1)
private abbrev rootModule := (commRingRootsOfUnity (n + 1)).obj (CommRingCat.of Ω)
private abbrev rootForget := forget (ModuleCat (ZMod (n + 1)))

private def pointEvaluation (U : (Base R).Etale) (x : (rootPoint R Ω).fiber.obj U) :
    Γ(U.left, ⊤) ⟶ CommRingCat.of Ω :=
  x.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom

/-- Evaluate the roots of unity of an étale neighborhood at its chosen lift of the point. -/
def affineRootEvaluation (U : (Base R).Etale) (x : (rootPoint R Ω).fiber.obj U) :
    (rootPresheaf R n).obj (op U) ⟶ rootModule Ω n :=
  (commRingRootsOfUnity (n + 1)).map (pointEvaluation R Ω U x)

/-- The linear evaluation map out of the geometric stalk. -/
def affineRootModuleStalkHom :
    (rootPoint R Ω).presheafFiber.obj (rootPresheaf R n) ⟶ rootModule Ω n := by
  refine (rootPoint R Ω).presheafFiberDesc (affineRootEvaluation R Ω n) ?_
  intro U V f x
  change (commRingRootsOfUnity (n + 1)).map f.left.appTop ≫
    (commRingRootsOfUnity (n + 1)).map (pointEvaluation R Ω U x) =
      (commRingRootsOfUnity (n + 1)).map (pointEvaluation R Ω V ((rootPoint R Ω).fiber.map f x))
  rw [← Functor.map_comp]
  congr 1

theorem affineRootModuleStalkHom_germ (U : (Base R).Etale) (x : (rootPoint R Ω).fiber.obj U) :
    (rootPoint R Ω).toPresheafFiber U x (rootPresheaf R n) ≫ affineRootModuleStalkHom R Ω n =
      affineRootEvaluation R Ω n U x := by
  unfold affineRootModuleStalkHom
  apply CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc

private theorem spec_preimage_appTop {A B : CommRingCat.{0}} (g : Spec B ⟶ Spec A) :
    Spec.preimage g = (Scheme.ΓSpecIso A).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso B).hom := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  rw [Spec.preimage_map, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  simp

variable (hOrder : IsUnit (n + 1 : R))

private theorem rootEvaluation_yoneda (U : (Base R).Etale) (x : (rootPoint R Ω).fiber.obj U)
    (g : U ⟶ affineRootObject R n hOrder) :
    affineRootEvaluation R Ω n U x ((affineRootsSmallYonedaIso R n hOrder).hom.app (op U) g) =
      affineRootGeometricFiberEquiv R n Ω hOrder ((rootPoint R Ω).fiber.map g x) := by
  let A := CommRingCat.of (KummerRootAlgebra (R := R) n 1)
  let t : A := AdjoinRoot.root (X ^ (n + 1) - C ((1 : Rˣ) : R))
  change (_ : rootsOfUnity (n + 1) Ω) = _
  apply rootsOfUnity.coe_injective
  change (x.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom)
      (((Scheme.ΓSpecIso A).inv ≫ g.left.appTop) t) = Spec.preimage (x.left ≫ g.left) t
  rw [spec_preimage_appTop, Scheme.Hom.comp_appTop] <;> rfl

private theorem rootSetStalk_yoneda (U : (Base R).Etale) (x : (rootPoint R Ω).fiber.obj U)
    (g : U ⟶ affineRootObject R n hOrder) :
    affineEtaleRootsStalk R n hOrder Ω
      ((rootPoint R Ω).toPresheafFiber U x (rootPresheaf R n ⋙ rootForget n)
        ((affineRootsSmallYonedaIso R n hOrder).hom.app (op U) g)) =
      affineRootGeometricFiberEquiv R n Ω hOrder ((rootPoint R Ω).fiber.map g x) := by
  let p := rootPoint R Ω
  let Y := affineRootObject R n hOrder
  let ψ := (shrinkYonedaIsoYoneda (C := (Base R).Etale)).app Y ≪≫
    affineRootsSmallYonedaIso R n hOrder
  let j := p.shrinkYonedaCompPresheafFiberIso
  let s : (shrinkYoneda.{0}.obj Y).obj (op U) := shrinkYonedaObjObjEquiv.symm g
  let z := (affineRootsSmallYonedaIso R n hOrder).hom.app (op U) g
  have hz : ψ.hom.app (op U) s = z := by
    change (affineRootsSmallYonedaIso R n hOrder).hom.app (op U)
      (shrinkYonedaObjObjEquiv s) = _
    rw [show shrinkYonedaObjObjEquiv s = g from Equiv.apply_symm_apply _ _]
  have hv : ψ.inv.app (op U) z = s := by
    rw [← hz]
    exact (ψ.app (op U)).toEquiv.symm_apply_apply s
  have hj : j.inv.app Y (p.fiber.map g x) = p.toPresheafFiber U x (shrinkYoneda.{0}.obj Y) s :=
    (j.inv.naturality_apply g x).trans
      (p.presheafFiber_map_shrinkYoneda_map_shrinkYonedaCompPresheafFiberIso_inv_app g x)
  change affineRootGeometricFiberEquiv R n Ω hOrder
      (j.hom.app Y (p.presheafFiber.map ψ.inv
        (p.toPresheafFiber U x (rootPresheaf R n ⋙ rootForget n) z))) = _
  rw [p.toPresheafFiber_naturality_apply, hv, ← hj]
  exact congrArg (affineRootGeometricFiberEquiv R n Ω hOrder)
    ((j.app Y).toEquiv.apply_symm_apply (p.fiber.map g x))

/-- The actual geometric stalk of the roots presheaf is linearly equivalent to its roots module. -/
def affineRootModuleStalkEquiv :
    ((rootPoint R Ω).presheafFiber (A := ModuleCat (ZMod (n + 1)))).obj
      (rootPresheaf R n) ≃ₗ[ZMod (n + 1)] rootModule Ω n := by
  let p := rootPoint R Ω
  let P := rootPresheaf R n
  let k := (p.presheafFiberCompIso (rootForget n)).app P
  let e := k.toEquiv.symm.trans (affineEtaleRootsStalk R n hOrder Ω)
  refine LinearEquiv.ofBijective (affineRootModuleStalkHom R Ω n).hom ?_
  suffices h : (⇑(affineRootModuleStalkHom R Ω n).hom) = (e : _ → _) by
    rw [h]
    exact e.bijective
  funext a
  obtain ⟨U, x, z, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := P) a
  let g := (affineRootsSmallYonedaIso R n hOrder).inv.app (op U) z
  have hz : (affineRootsSmallYonedaIso R n hOrder).hom.app (op U) g = z :=
    ((affineRootsSmallYonedaIso R n hOrder).app (op U)).toEquiv.apply_symm_apply z
  have hforget : k.toEquiv (p.toPresheafFiber U x (P ⋙ rootForget n) z) =
      p.toPresheafFiber U x P z := by
    have h := p.toPresheafFiber_presheafFiberCompIso_hom_app (rootForget n) U x P
    exact congrArg (fun u : (P ⋙ rootForget n).obj (op U) ⟶
      (rootForget n).obj (p.presheafFiber.obj P) => u z) h
  have hundo : k.toEquiv.symm (p.toPresheafFiber U x P z) =
      p.toPresheafFiber U x (P ⋙ rootForget n) z := by
    rw [← hforget, Equiv.symm_apply_apply]
  have hEv := congrArg (fun u : P.obj (op U) ⟶ rootModule Ω n => u z)
    (affineRootModuleStalkHom_germ R Ω n U x)
  change affineRootModuleStalkHom R Ω n (p.toPresheafFiber U x P z) =
    affineEtaleRootsStalk R n hOrder Ω (k.toEquiv.symm (p.toPresheafFiber U x P z))
  rw [hundo]
  calc
    _ = affineRootEvaluation R Ω n U x z := hEv
    _ = _ := by
      rw [← hz, rootEvaluation_yoneda, rootSetStalk_yoneda]

#print axioms affineRootModuleStalkHom_germ
#print axioms affineRootModuleStalkEquiv

end

end K124
