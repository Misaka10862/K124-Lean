import EtaleRootGeometricFiber
import EtaleRootsRepresentable
import Mathlib.CategoryTheory.ShrinkYoneda

/-! The stalk of the actual small étale roots-of-unity presheaf on an affine base. -/

namespace K124

open AlgebraicGeometry CategoryTheory Opposite Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (R : Type) [CommRing R] (n : ℕ) (hOrder : IsUnit (n + 1 : R))

private abbrev Base := Spec (CommRingCat.of R)
private abbrev RootAlg := KummerRootAlgebra (R := R) n 1
private abbrev RootObj := affineRootObject R n hOrder
private abbrev rootGenerator := AdjoinRoot.root (X ^ (n + 1) - C ((1 : Rˣ) : R))

private def rootSectionsEquiv (U : (Base R).Etale) :
    (U ⟶ RootObj R n hOrder) ≃ rootsOfUnity (n + 1) (Γ(U.left, ⊤) : Type) := by
  let A := CommRingCat.of (RootAlg R n)
  let i : CommRingCat.of R ⟶ A := CommRingCat.ofHom (algebraMap _ _)
  let η : CommRingCat.of R ⟶ Γ(U.left, ⊤) := (Scheme.ΓSpecIso _).inv ≫ U.hom.appTop
  letI : Algebra R (Γ(U.left, ⊤) : Type) := η.hom.toAlgebra
  let e : (U ⟶ RootObj R n hOrder) ≃ (RootAlg R n →ₐ[R] Γ(U.left, ⊤)) := {
    toFun f :=
      let φ : A ⟶ Γ(U.left, ⊤) := (Scheme.ΓSpecIso A).inv ≫ f.left.appTop
      { φ.hom with
        commutes' := fun x => by
          have hOver : f.left ≫ Spec.map i = U.hom := f.w
          have hΓ : i ≫ φ = η := by
            unfold φ η
            rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, hOver]
          exact congrArg (fun a : CommRingCat.of R ⟶ Γ(U.left, ⊤) => a x) hΓ }
    invFun a :=
      let φ : A ⟶ Γ(U.left, ⊤) := CommRingCat.ofHom a.toRingHom
      let f : U.left ⟶ Spec A := (ΓSpec.adjunction.homEquiv U.left (op A)) φ.op
      MorphismProperty.Over.homMk f (by
        change f ≫ Spec.map i = U.hom
        apply AlgebraicGeometry.ext_to_Spec
        change (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (f ≫ Spec.map i).appTop = η
        rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
        have hf : (Scheme.ΓSpecIso A).inv ≫ f.appTop = φ := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ
        rw [hf]
        apply ConcreteCategory.hom_ext
        intro x
        exact a.commutes x)
    left_inv f := by
      apply (Scheme.Etale.forget (Base R)).map_injective
      apply Over.OverMorphism.ext
      apply AlgebraicGeometry.ext_to_Spec
      exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _
    right_inv a := by
      apply AlgHom.coe_ringHom_injective
      exact congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv
        (CommRingCat.ofHom a.toRingHom)) }
  exact e.trans (affineRootAlgHomEquiv n)

/-- The relative root object represents the underlying presheaf on the small étale site. -/
def affineRootsSmallYonedaIso : yoneda.obj (RootObj R n hOrder) ≅
    etaleRootsPresheaf (Base R) (n + 1) ⋙ forget (ModuleCat (ZMod (n + 1))) := by
  refine NatIso.ofComponents (fun U => (rootSectionsEquiv R n hOrder U.unop).toIso) ?_
  intro U V f
  apply ConcreteCategory.hom_ext
  intro g
  apply Additive.toMul.injective
  apply rootsOfUnity.coe_injective
  change ((Scheme.ΓSpecIso (.of (RootAlg R n))).inv ≫ (f.unop.left ≫ g.left).appTop)
      (rootGenerator R n) =
    f.unop.left.appTop (((Scheme.ΓSpecIso (.of (RootAlg R n))).inv ≫ g.left.appTop)
      (rootGenerator R n))
  rw [Scheme.Hom.comp_appTop] <;> rfl

variable (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra R Ω]

private abbrev affinePoint := Scheme.pointSmallEtale
  (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))

/-- The underlying geometric stalk of the actual roots presheaf is the unit-root set. -/
def affineEtaleRootsStalk :
    ((affinePoint R Ω).presheafFiber (A := Type)).obj
      (etaleRootsPresheaf (Base R) (n + 1) ⋙ forget (ModuleCat (ZMod (n + 1)))) ≃
      rootsOfUnity (n + 1) Ω := by
  let root := RootObj R n hOrder
  let p := affinePoint R Ω
  let h := (shrinkYonedaIsoYoneda (C := (Base R).Etale)).app root ≪≫
    affineRootsSmallYonedaIso R n hOrder
  let i := p.presheafFiber.mapIso h
  let j := p.shrinkYonedaCompPresheafFiberIso.app root
  exact (i.symm ≪≫ j ≪≫ (affineRootGeometricFiberEquiv R n Ω hOrder).toIso).toEquiv

#print axioms affineRootsSmallYonedaIso
#print axioms affineEtaleRootsStalk

end

end K124
