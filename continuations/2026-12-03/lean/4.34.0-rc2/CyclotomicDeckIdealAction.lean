import CyclotomicDeckCharacter
import CyclotomicLocalizedAlgebra
import ClassGroupExtensionNaturality
import CyclotomicLocalizedClassGroup
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

open NumberField AlgebraicGeometry CategoryTheory Polynomial
noncomputable section
namespace K124
variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {ℓ} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ)

theorem localizedCyclotomic_root :
    primeCyclotomicAlgebraLocalizedEquiv ℓ hζ (primeDeckRoot ℓ) =
      algebraMap (𝓞 K) (Localization.Away (ℓ : 𝓞 K)) hζ.toInteger := by
  simp only [primeDeckRoot, primeCyclotomicAlgebraLocalizedEquiv, RingEquiv.ofRingHom_apply, AdjoinRoot.lift_root]
  change algebraMap (𝓞 K) _ (integerCyclotomicAlgebraEquiv ℓ hζ (AdjoinRoot.root _)) = _
  apply congrArg
  exact RingOfIntegers.ext (integerCyclotomicAlgebraEquiv_root ℓ hζ)

theorem primeDeck_commutes_integralGalois (σ : Gal(K/ℚ)) :
    let e := primeCyclotomicAlgebraLocalizedEquiv ℓ hζ
    let u := IsCyclotomicExtension.Rat.galEquivZMod ℓ K σ
    let τ := (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
    (e.toRingHom.comp (primeDeckPowerEquiv ℓ u).toRingHom) =
      (awayNatCastRingEquiv (A := Localization.Away (ℓ : 𝓞 K)) ℓ τ).toRingHom.comp e.toRingHom := by
  dsimp only
  apply AdjoinRoot.ringHom_ext
  · apply IsLocalization.ringHom_ext (Submonoid.powers (ℓ : ℤ))
    exact Subsingleton.elim _ _
  · let e := primeCyclotomicAlgebraLocalizedEquiv ℓ hζ
    let u := IsCyclotomicExtension.Rat.galEquivZMod ℓ K σ
    let τ := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    let B := Localization.Away (ℓ : 𝓞 K)
    change e (primeDeckPowerHom ℓ u (primeDeckRoot ℓ)) =
      awayNatCastRingEquiv (A := B) ℓ τ (e (primeDeckRoot ℓ))
    rw [primeDeckPowerHom_root, map_pow]
    have hroot : e (primeDeckRoot ℓ) = algebraMap (𝓞 K) B hζ.toInteger := localizedCyclotomic_root ℓ hζ
    rw [hroot, ← map_pow]
    letI : IsDedekindDomain B := cyclotomicLocalization_isDedekindDomain ℓ K
    letI : Module.IsTorsionFree (𝓞 K) B := Module.isTorsionFree_iff_algebraMap_injective.mpr
      (IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors
        (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero : (ℓ : 𝓞 K) ≠ 0)))
    have hc := DFunLike.congr_fun (awayNatCastRingEquiv_commutes (A := B) ℓ τ) hζ.toInteger
    change awayNatCastRingEquiv (A := B) ℓ τ ((algebraMap (𝓞 K) B) hζ.toInteger) =
      algebraMap (𝓞 K) B (τ hζ.toInteger) at hc
    rw [hc]
    apply congrArg
    apply RingOfIntegers.ext
    change ζ ^ (u : ZMod ℓ).val = σ ζ
    exact (IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq ℓ K σ hζ.pow_eq_one).symm

#print axioms localizedCyclotomic_root
#print axioms primeDeck_commutes_integralGalois
end K124
