import EtaleBrauerCharacter
import CyclotomicLocalizedAlgebra

open CategoryTheory AlgebraicGeometry Stacks.Kummer Stacks.EtaleCohomology NumberField
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

theorem etaleBrauerPullback_comp {X Y Z : Scheme.{0}} (a : Y ⟶ X) (b : Z ⟶ Y)
    (x : (multiplicativeSheaf.{0,0} X).H 2) :
    etaleBrauerPullback b (etaleBrauerPullback a x) = etaleBrauerPullback (b ≫ a) x := by
  have hres := etaleCohomologyRestrictionMap_comp_eq_map_hom.{0,0,1} a b (b ≫ a) rfl
    (multiplicativeSheaf.{0,0} X) 2 x
  simp only [etaleBrauerPullback, AddMonoidHom.comp_apply, Sheaf.H.map_apply]
  rw [etaleCohomologyRestrictionMap_comp_mk₀, hres, Sheaf.H.map_apply,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀,
    multiplicativeInverseImageComparison_comp a b (b ≫ a) rfl, Iso.hom_inv_id_app_assoc]

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)

def cyclotomicLiftToRing {A : Type} [CommRing A] (f : 𝓞 K →+* A) (hf : IsUnit (f (p : 𝓞 K))) :
    AdjoinRoot (Polynomial.cyclotomic p (Localization.Away (p : ℤ))) →+* A :=
  (IsLocalization.Away.lift (p : 𝓞 K) (S := Localization.Away (p : 𝓞 K)) hf).comp
    (primeCyclotomicAlgebraLocalizedEquiv p hζ).toRingHom

def cyclotomicPointFromIntegers {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (hf : IsUnit (f (p : 𝓞 K))) : Spec (.of A) ⟶ integralRootCover p :=
  Spec.map (CommRingCat.ofHom (cyclotomicLiftToRing p hζ f hf))

theorem cyclotomicPointFromIntegers_comp {A B : Type} [CommRing A] [CommRing B]
    (f : 𝓞 K →+* A) (hf : IsUnit (f (p : 𝓞 K))) (g : A →+* B) :
    Spec.map (CommRingCat.ofHom g) ≫ cyclotomicPointFromIntegers p hζ f hf =
      cyclotomicPointFromIntegers p hζ (g.comp f) (hf.map g) := by
  let e := (primeCyclotomicAlgebraLocalizedEquiv p hζ).toRingHom
  have hg : g.comp (IsLocalization.Away.lift (p : 𝓞 K) (S := Localization.Away (p : 𝓞 K)) hf) =
      IsLocalization.Away.lift (p : 𝓞 K) (S := Localization.Away (p : 𝓞 K)) (g := g.comp f) (hf.map g) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : 𝓞 K))
    ext1 x
    simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change g.comp ((IsLocalization.Away.lift (p : 𝓞 K) hf).comp e) =
    (IsLocalization.Away.lift (p : 𝓞 K) (g := g.comp f) (hf.map g)).comp e
  rw [← RingHom.comp_assoc, hg]

#print axioms etaleBrauerPullback_comp
#print axioms cyclotomicPointFromIntegers_comp
end K124
