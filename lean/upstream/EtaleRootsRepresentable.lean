import EtaleCyclotomicTwist
import EtaleKummerPolynomial
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.Subcanonical

/-! The roots of unity used in the Tate twist are represented by the usual affine scheme. -/

namespace K124

open AlgebraicGeometry CategoryTheory Opposite Polynomial

noncomputable section

private abbrev IntegralRoots (n : ℕ) := KummerRootAlgebra (R := ℤ) n 1

private abbrev integralRoot (n : ℕ) : IntegralRoots n :=
  AdjoinRoot.root (X ^ (n + 1) - C (1 : ℤ))

/-- Ring maps out of the integral root algebra classify actual roots of unity. -/
def integralRootHomEquiv (n : ℕ) (S : Type) [CommRing S] :
    (IntegralRoots n →+* S) ≃ rootsOfUnity (n + 1) S where
  toFun f := rootsOfUnity.mkOfPowEq (f (integralRoot n)) (by
    rw [← map_pow]
    have h : integralRoot n ^ (n + 1) = 1 := by
      simpa only [Units.val_one, map_one] using kummerRoot_pow (R := ℤ) n (1 : ℤˣ)
    rw [h, map_one])
  invFun ζ := AdjoinRoot.lift (Int.castRingHom S) ((ζ : Sˣ) : S) (by
    have hζ := (mem_rootsOfUnity' (n + 1) (ζ : Sˣ)).mp ζ.property
    change (X ^ (n + 1) - C (1 : ℤ)).eval₂ (Int.castRingHom S) ((ζ : Sˣ) : S) = 0
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, map_one, hζ, sub_self])
  left_inv f := by
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    · rw [AdjoinRoot.lift_root, rootsOfUnity.coe_mkOfPowEq] <;> rfl
  right_inv ζ := by
    apply rootsOfUnity.coe_injective
    simp only [rootsOfUnity.coe_mkOfPowEq, integralRoot]
    exact AdjoinRoot.lift_root _

private def specSectionEquiv (A : CommRingCat.{0}) (U : Scheme.{0}) :
    (U ⟶ Spec A) ≃ (A ⟶ Γ(U, ⊤)) where
  toFun f := (Scheme.ΓSpecIso A).inv ≫ f.appTop
  invFun g := (ΓSpec.adjunction.homEquiv U (op A)) g.op
  left_inv f := by
    apply AlgebraicGeometry.ext_to_Spec
    exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _
  right_inv g := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv g

private def ringMorphismEquiv (A B : CommRingCat.{0}) : (A ⟶ B) ≃ (A →+* B) where
  toFun f := f.hom
  invFun f := CommRingCat.ofHom f
  left_inv f := by cases f; rfl
  right_inv _ := rfl

private def bigRootsPresheaf (n : ℕ) : Scheme.{0}ᵒᵖ ⥤ Type :=
  Scheme.Γ ⋙ commRingRootsOfUnity (n + 1) ⋙ forget (ModuleCat (ZMod (n + 1)))

set_option backward.isDefEq.respectTransparency false in
/-- The adjunction between global sections and spectrum identifies the functor of points
of the root scheme with the underlying presheaf of roots. -/
def integralRootsYonedaIso (n : ℕ) :
    yoneda.obj (Spec (.of (IntegralRoots n))) ≅ bigRootsPresheaf n := by
  let A : CommRingCat.{0} := .of (IntegralRoots n)
  refine NatIso.ofComponents (fun U ↦ (Equiv.trans (specSectionEquiv A U.unop)
    (Equiv.trans (ringMorphismEquiv A Γ(U.unop, ⊤))
      (integralRootHomEquiv n (Γ(U.unop, ⊤) : Type)))).toIso) ?_
  intro U V f
  apply ConcreteCategory.hom_ext
  intro g
  apply Additive.toMul.injective
  apply rootsOfUnity.coe_injective
  change ((Scheme.ΓSpecIso A).inv ≫ (f.unop ≫ g).appTop) (integralRoot n) =
    f.unop.appTop (((Scheme.ΓSpecIso A).inv ≫ g.appTop) (integralRoot n))
  rw [Scheme.Hom.comp_appTop] <;> rfl

/-- The presheaf underlying the roots-of-unity module satisfies descent for the small
étale topology. -/
theorem etaleRootsPresheaf_isSheaf (X : Scheme.{0}) (n : ℕ) :
    Presheaf.IsSheaf X.smallEtaleTopology
      (etaleRootsPresheaf X (n + 1) ⋙ forget (ModuleCat (ZMod (n + 1)))) := by
  haveI : Scheme.etaleTopology.{0}.Subcanonical := by
    apply GrothendieckTopology.Subcanonical.of_le (K := Scheme.fppfTopology)
    apply Scheme.grothendieckTopology_monotone
    intro U V f hf
    haveI : Etale f := hf
    exact ⟨inferInstance, inferInstance⟩
  let I := Scheme.Etale.forget X
  haveI : I.LocallyCoverDense (Scheme.etaleTopology.over X) :=
    inferInstanceAs ((MorphismProperty.Over.forget
      (show MorphismProperty Scheme.{0} from @Etale) ⊤ X).LocallyCoverDense _)
  haveI : RepresentablyFlat I := flat_of_preservesFiniteLimits I
  haveI : I.IsContinuous X.smallEtaleTopology (Scheme.etaleTopology.over X) :=
    Functor.isContinuous_iff_coverPreserving.mpr
      (I.coverPreserving_restrictedTopology (Scheme.etaleTopology.over X))
  let F := I ⋙ Over.forget X
  haveI : F.IsContinuous X.smallEtaleTopology Scheme.etaleTopology :=
    Functor.isContinuous_comp I (Over.forget X) _ (Scheme.etaleTopology.over X) _
  have hRoots : Presheaf.IsSheaf Scheme.etaleTopology (bigRootsPresheaf n) :=
    (Presheaf.isSheaf_of_iso_iff (integralRootsYonedaIso n)).mp
      ((isSheaf_iff_isSheaf_of_type _ _).2
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _))
  exact F.op_comp_isSheaf_of_isSheaf X.smallEtaleTopology Scheme.etaleTopology _ hRoots

#print axioms integralRootHomEquiv
#print axioms integralRootsYonedaIso
#print axioms etaleRootsPresheaf_isSheaf

end

end K124
