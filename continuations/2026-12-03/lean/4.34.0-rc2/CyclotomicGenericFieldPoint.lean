import Integer124LocalGlobalEndpoint
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.GenericPointDirectImage

open CategoryTheory AlgebraicGeometry Stacks.Kummer Stacks.EtaleCohomology NumberField
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)

local notation "A₀" => AdjoinRoot (Polynomial.cyclotomic p (Localization.Away (p : ℤ)))
local instance : IsDomain A₀ := primeIntegerCyclotomicCover_isDomain p

/-- The number-field point on the original cover is precisely its generic
point, with the field isomorphism included as part of the conclusion. -/
theorem numberFieldPoint_is_generic :
    ∃ e : K ≃+* (Spec (.of A₀)).functionField,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ numberFieldPointOnRootCover p hζ =
        genericPointInclusion (Spec (.of A₀)) := by
  let B := Localization.Away (p : 𝓞 K)
  let hunit : IsUnit ((algebraMap (𝓞 K) K) (p : 𝓞 K)) := by
    rw [map_natCast]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let e := primeCyclotomicAlgebraLocalizedEquiv p hζ
  let j : B →+* K := IsLocalization.Away.lift (p : 𝓞 K) hunit
  have hj (a : 𝓞 K) : j (algebraMap (𝓞 K) B a) = algebraMap (𝓞 K) K a :=
    IsLocalization.Away.lift_eq _ _ _
  have hi : Function.Injective j := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (p : 𝓞 K)) j).2
    intro x y
    constructor
    · exact congrArg j
    · rw [hj, hj]
      intro h; exact congrArg _ ((IsFractionRing.injective (𝓞 K) K) h)
  let f := j.comp e.toRingHom
  let : Algebra A₀ K := f.toAlgebra
  let : FaithfulSMul A₀ K := (faithfulSMul_iff_algebraMap_injective A₀ K).mpr (hi.comp e.injective)
  let : IsFractionRing A₀ K := IsFractionRing.of_field A₀ K fun z => by
    obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective (𝓞 K) z
    refine ⟨e.symm (algebraMap _ B a), e.symm (algebraMap _ B b), ?_⟩
    change z = j (e (e.symm _)) / j (e (e.symm _))
    simpa only [e.apply_symm_apply,hj] using hab.symm
  let S := CommRingCat.of A₀
  let L := (Spec S).functionField
  let : Algebra A₀ L := instAlgebraCarrierFunctionFieldSpec S
  let : IsFractionRing A₀ L := functionField_isFractionRing_of_affine S
  let eK : K ≃ₐ[A₀] L := IsLocalization.algEquiv (nonZeroDivisors A₀) K L
  refine ⟨eK.toRingEquiv, ?_⟩
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom f) = (Spec S).fromSpecStalk _
  rw [← Spec.map_comp, Spec.fromSpecStalk_eq']
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact eK.commutes a

/-- Injectivity at the scheme-theoretic generic point implies the exact
generic detection hypothesis used in the local-global endpoint. -/
theorem coverBrauerGenericDetectsTorsion_of_generic_injective
    (hj : Function.Injective (etaleBrauerPullback (genericPointInclusion (Spec (.of A₀))))) :
    coverBrauerGenericDetectsTorsion p := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  obtain ⟨e, he⟩ := numberFieldPoint_is_generic p hζ
  intro b _ hb
  apply hj
  rw [map_zero, ← he, ← etaleBrauerPullback_comp]
  change etaleBrauerPullback _ (etaleBrauerPullback (canonicalNumberFieldPoint p) b) = 0
  rw [hb, map_zero]

#print axioms numberFieldPoint_is_generic
#print axioms coverBrauerGenericDetectsTorsion_of_generic_injective
end K124
