import EtaleRootGeometricFiber

/-! The action of a geometric-field automorphism on the actual affine root fiber. -/

namespace K124

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable (R Ω : Type u) [CommRing R] [Field Ω] [IsSepClosed Ω] [Algebra R Ω]

private abbrev affinePointMap : Spec (.of Ω) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R Ω))

/-- The contravariant morphism induced on the chosen geometric point. -/
def affineGeometricPointMap (σ : Ω ≃ₐ[R] Ω) :
    Over.mk (affinePointMap R Ω) ⟶ Over.mk (affinePointMap R Ω) :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ affinePointMap R Ω = affinePointMap R Ω
    unfold affinePointMap
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply ConcreteCategory.hom_ext
    intro x
    exact σ.commutes x)

variable (n : ℕ) (hOrder : IsUnit (n + 1 : R))

private abbrev RootFiber := (Scheme.pointSmallEtale (affinePointMap R Ω)).fiber.obj
  (affineRootObject R n hOrder)

/-- Precompose a lift of the geometric point by the morphism of the field automorphism. -/
def affineRootFiberAction (σ : Ω ≃ₐ[R] Ω) (f : RootFiber R Ω n hOrder) :
    RootFiber R Ω n hOrder := affineGeometricPointMap R Ω σ ≫ f

theorem affineRootFiberAction_value (σ : Ω ≃ₐ[R] Ω) (f : RootFiber R Ω n hOrder) :
    affineRootGeometricFiberEquiv R n Ω hOrder (affineRootFiberAction R Ω n hOrder σ f) =
      restrictRootsOfUnity σ.toRingHom.toMonoidHom (n + 1)
        (affineRootGeometricFiberEquiv R n Ω hOrder f) := by
  let A := CommRingCat.of (KummerRootAlgebra (R := R) n 1)
  let g : Spec (.of Ω) ⟶ Spec A := f.left
  let p := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hCat : Spec.preimage (p ≫ g) = Spec.preimage g ≫ CommRingCat.ofHom σ.toRingHom := by
    rw [Spec.preimage_comp]
    exact congrArg (Spec.preimage g ≫ ·) (Spec.preimage_map (CommRingCat.ofHom σ.toRingHom))
  have hAlg : affineRootGeometricFiberAlgHom R n Ω hOrder (affineRootFiberAction R Ω n hOrder σ f) =
      σ.toAlgHom.comp (affineRootGeometricFiberAlgHom R n Ω hOrder f) := by
    apply AlgHom.coe_ringHom_injective
    exact congrArg CommRingCat.Hom.hom hCat
  change affineRootAlgHomEquiv n (affineRootGeometricFiberAlgHom R n Ω hOrder
      (affineRootFiberAction R Ω n hOrder σ f)) = _
  rw [hAlg]
  exact affineRootAlgHomEquiv_comp n σ.toAlgHom _

#print axioms affineRootFiberAction_value

end

end K124
