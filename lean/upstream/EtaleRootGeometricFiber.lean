import EtaleKummerPolynomial
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-! The generic geometric fiber of the affine étale root cover. -/

namespace K124

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

universe u

variable (R : Type u) [CommRing R]

private abbrev AffineRootAlgebra (n : ℕ) := KummerRootAlgebra (R := R) n 1

private abbrev affineRoot (n : ℕ) : AffineRootAlgebra R n :=
  AdjoinRoot.root (X ^ (n + 1) - C ((1 : Rˣ) : R))

variable {R} {S : Type u} [CommRing S] [Algebra R S]

/-- Evaluation at the distinguished root identifies algebra maps with actual units of finite order. -/
def affineRootAlgHomEquiv (n : ℕ) :
    (AffineRootAlgebra R n →ₐ[R] S) ≃ rootsOfUnity (n + 1) S where
  toFun f := rootsOfUnity.mkOfPowEq (f (affineRoot R n)) (by
    rw [← map_pow]
    have h : affineRoot R n ^ (n + 1) = 1 := by
      simpa only [affineRoot, Units.val_one, map_one] using kummerRoot_pow (R := R) n (1 : Rˣ)
    rw [h, map_one])
  invFun ζ := AdjoinRoot.liftAlgHom _ (Algebra.ofId R S) ((ζ : Sˣ) : S) (by
    have hζ := (mem_rootsOfUnity' (n + 1) (ζ : Sˣ)).mp ζ.property
    change (X ^ (n + 1) - C (1 : R)).eval₂ (algebraMap R S) ((ζ : Sˣ) : S) = 0
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, map_one, hζ, sub_self])
  left_inv f := by
    apply AdjoinRoot.algHom_ext
    simp only [rootsOfUnity.coe_mkOfPowEq, AdjoinRoot.liftAlgHom_root, affineRoot]
  right_inv ζ := by
    apply rootsOfUnity.coe_injective
    simp only [rootsOfUnity.coe_mkOfPowEq, AdjoinRoot.liftAlgHom_root, affineRoot]

theorem affineRootAlgHomEquiv_comp (n : ℕ) {T : Type u} [CommRing T] [Algebra R T]
    (f : S →ₐ[R] T) (g : AffineRootAlgebra R n →ₐ[R] S) :
    affineRootAlgHomEquiv n (f.comp g) =
      restrictRootsOfUnity f.toRingHom.toMonoidHom (n + 1) (affineRootAlgHomEquiv n g) := by
  apply rootsOfUnity.coe_injective
  rfl

variable (R) (n : ℕ)

private def affineRootStructure : Spec (.of (AffineRootAlgebra R n)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (AffineRootAlgebra R n)))

/-- The relative root scheme is a small étale object when the root order is a unit. -/
def affineRootObject (hOrder : IsUnit (n + 1 : R)) : (Spec (.of R)).Etale := by
  haveI : Etale (affineRootStructure R n) := kummerRootSpec_etale n 1 hOrder
  exact Scheme.Etale.mk (affineRootStructure R n)

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω]

private def affineGeometricPoint : Spec (.of Ω) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R Ω))

variable (hOrder : IsUnit (n + 1 : R))

/-- Points on the étale root object over the affine geometric point are
algebra maps from the root ring to the geometric field. -/
def affineRootGeometricFiberAlgHom :
    ((Scheme.pointSmallEtale (affineGeometricPoint R Ω)).fiber.obj (affineRootObject R n hOrder)) ≃
      (AffineRootAlgebra R n →ₐ[R] Ω) where
  toFun f :=
    let g : Spec (.of Ω) ⟶ Spec (.of (AffineRootAlgebra R n)) := f.left
    let φ := Spec.preimage g
    { φ.hom with
      commutes' := fun x => by
        have hw : g ≫ affineRootStructure R n = affineGeometricPoint R Ω := Over.w f
        have hp : Spec.preimage (affineRootStructure R n) ≫ φ = Spec.preimage (affineGeometricPoint R Ω) :=
          (Spec.preimage_comp g (affineRootStructure R n)).symm.trans
            (congrArg (fun f : Spec (.of Ω) ⟶ Spec (.of R) => Spec.preimage f) hw)
        have hp' : CommRingCat.ofHom (algebraMap R (AffineRootAlgebra R n)) ≫ φ =
            CommRingCat.ofHom (algebraMap R Ω) := by
          simpa only [affineRootStructure, affineGeometricPoint, Spec.preimage_map] using hp
        exact congrArg (fun a : CommRingCat.of R ⟶ CommRingCat.of Ω => a x) hp' }
  invFun a := Over.homMk (Spec.map (CommRingCat.ofHom a.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫ affineRootStructure R n = affineGeometricPoint R Ω
    rw [affineRootStructure, affineGeometricPoint, ← Spec.map_comp]
    apply congrArg Spec.map
    apply ConcreteCategory.hom_ext
    intro x
    exact a.commutes x)
  left_inv f := by
    apply Over.OverMorphism.ext
    exact Spec.map_preimage f.left
  right_inv a := by
    apply AlgHom.coe_ringHom_injective
    change (Spec.preimage (Spec.map (CommRingCat.ofHom a.toRingHom))).hom = a.toRingHom
    rw [Spec.preimage_map, CommRingCat.hom_ofHom]

/-- The actual fiber of the étale root object identifies with roots of unity in the geometric field. -/
def affineRootGeometricFiberEquiv :
    ((Scheme.pointSmallEtale (affineGeometricPoint R Ω)).fiber.obj (affineRootObject R n hOrder)) ≃
      rootsOfUnity (n + 1) Ω :=
  (affineRootGeometricFiberAlgHom R n Ω hOrder).trans (affineRootAlgHomEquiv n)

#print axioms affineRootAlgHomEquiv_comp
#print axioms affineRootGeometricFiberEquiv

end

end K124
