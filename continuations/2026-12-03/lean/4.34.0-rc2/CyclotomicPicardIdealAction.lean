import AffinePicardNaturality
import ClassGroupPicNaturality
import CyclotomicDeckIdealAction
import CyclotomicIdealDetection

namespace K124
open CategoryTheory AlgebraicGeometry NumberField
open scoped nonZeroDivisors
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem classGroup_square {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (e : R ≃+* S) (a : R ≃+* R) (b : S ≃+* S)
    (h : e.toRingHom.comp a.toRingHom = b.toRingHom.comp e.toRingHom) (c : ClassGroup R) :
    ClassGroup.mulEquiv e (ClassGroup.mulEquiv a c) =
      ClassGroup.mulEquiv b (ClassGroup.mulEquiv e c) := by
  apply (ClassGroup.equivPic S).injective
  rw [← classGroup_equivPic_natural, ← classGroup_equivPic_natural, ← classGroup_equivPic_natural,
    ← classGroup_equivPic_natural, CommRing.Pic.mapRingHom_mapRingHom,
    CommRing.Pic.mapRingHom_mapRingHom, h]

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {ℓ} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ)

/-- The arithmetic identification of the Picard group of the integral root
cover carries geometric deck pullback to Galois transport of integral ideals. -/
theorem integralRootCoverPicardClassGroup_deck (σ : Gal(K/ℚ))
    (x : Stacks.Picard.ofScheme (integralRootCover ℓ)) :
    integralRootCoverPicardClassGroup ℓ hζ
      (Stacks.Picard.schemePullbackClassHom (primeCyclotomicDeck ℓ
        (IsCyclotomicExtension.Rat.galEquivZMod ℓ K σ)).hom x) =
      Additive.ofMul (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
        (integralRootCoverPicardClassGroup ℓ hζ x).toMul) := by
  let A := primeDeckAlgebra ℓ
  let B := Localization.Away (ℓ : 𝓞 K)
  let : IsDomain A := primeIntegerCyclotomicCover_isDomain ℓ
  let : IsDedekindDomain B := cyclotomicLocalization_isDedekindDomain ℓ K
  let : Module.IsTorsionFree (𝓞 K) B := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors
      (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero : (ℓ : 𝓞 K) ≠ 0)))
  let u := IsCyclotomicExtension.Rat.galEquivZMod ℓ K σ
  let a := (primeDeckPowerEquiv ℓ u).toRingEquiv
  let τ := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let σB := awayNatCastRingEquiv (A := B) ℓ τ
  let e := primeCyclotomicAlgebraLocalizedEquiv ℓ hζ
  let E := cyclotomicClassGroupAwayEquiv ℓ K hζ
  let P := affineRingPicardEquiv (.of A)
  let d := (primeCyclotomicDeck ℓ u).hom
  have hP : (P.symm (Stacks.Picard.schemePullbackClassHom d x)).toMul =
      CommRing.Pic.mapRingHom a.toRingHom (P.symm x).toMul := by
    apply (show Function.Injective (fun z : CommRing.Pic A => P (Additive.ofMul z)) from P.injective)
    change P (P.symm _) = _
    rw [P.apply_symm_apply]
    have h := affineRingPicardEquiv_naturality (CommRingCat.ofHom a.toRingHom) (P.symm x).toMul
    change Stacks.Picard.schemePullbackClassHom d (P (P.symm x)) = _ at h
    simpa only [P.apply_symm_apply] using! h
  apply Additive.toMul.injective
  change E.symm (ClassGroup.mulEquiv e ((ClassGroup.equivPic A).symm
    (P.symm (Stacks.Picard.schemePullbackClassHom d x)).toMul)) =
      ClassGroup.mulEquiv τ (E.symm (ClassGroup.mulEquiv e ((ClassGroup.equivPic A).symm (P.symm x).toMul)))
  rw [hP, classGroup_equivPic_symm_natural, classGroup_square e a σB (primeDeck_commutes_integralGalois ℓ hζ σ)]
  apply E.injective
  rw [E.apply_symm_apply]
  symm
  change ClassGroup.extendedHom (𝓞 K) B (ClassGroup.mulEquiv τ (E.symm _)) = _
  rw [classGroupExtension_awayNatCast (A := B) ℓ τ]
  change ClassGroup.mulEquiv σB (E (E.symm _)) = _
  rw [E.apply_symm_apply]

/-- The same equality on the actual quotients by ℓ multiples. -/
theorem integralRootCoverPicardModEquiv_deck (σ : Gal(K/ℚ))
    (x : NsmulQuotient ℓ (Stacks.Picard.ofScheme (integralRootCover ℓ))) :
    integralRootCoverPicardModEquiv ℓ hζ
      (nsmulQuotientMap ℓ (Stacks.Picard.schemePullbackClassHom (primeCyclotomicDeck ℓ
        (IsCyclotomicExtension.Rat.galEquivZMod ℓ K σ)).hom) x) =
      nsmulQuotientMap ℓ (ClassGroup.mulEquiv
        (RingOfIntegers.mapRingEquiv σ.toRingEquiv)).toMonoidHom.toAdditive
          (integralRootCoverPicardModEquiv ℓ hζ x) := by
  let A := Stacks.Picard.ofScheme (integralRootCover ℓ)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (ℓ • AddMonoidHom.id A).range x
  exact congrArg (QuotientAddGroup.mk' (ℓ • AddMonoidHom.id
    (Additive (ClassGroup (𝓞 K)))).range) (integralRootCoverPicardClassGroup_deck ℓ hζ σ a)

#print axioms integralRootCoverPicardClassGroup_deck
#print axioms integralRootCoverPicardModEquiv_deck
end
end K124
