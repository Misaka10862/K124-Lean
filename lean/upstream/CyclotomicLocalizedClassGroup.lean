import ClassGroupAwayPrincipalPrime
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! Inverting the conductor preserves the ordinary cyclotomic ideal class group. -/

namespace K124

open NumberField
open scoped nonZeroDivisors

noncomputable section

variable (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [NumberField K]

local notation "Oaway" => Localization.Away (ℓ : 𝓞 K)

private theorem conductorPower_mem_nonZeroDivisors :
    Submonoid.powers (ℓ : 𝓞 K) ≤ (𝓞 K)⁰ := by
  have hℓ : (ℓ : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  rintro _ ⟨n, rfl⟩
  exact pow_mem (mem_nonZeroDivisors_iff_ne_zero.mpr hℓ) n

local instance : IsDomain Oaway :=
  IsLocalization.isDomain_localization (conductorPower_mem_nonZeroDivisors ℓ K)

local instance : Module.IsTorsionFree (𝓞 K) Oaway :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    (IsLocalization.injective Oaway (conductorPower_mem_nonZeroDivisors ℓ K))

theorem cyclotomicLocalization_isDedekindDomain : IsDedekindDomain Oaway :=
  IsLocalization.isDedekindDomain (𝓞 K) (conductorPower_mem_nonZeroDivisors ℓ K) Oaway

variable [IsCyclotomicExtension {ℓ} ℚ K] {ζ : K}

/-- Inverting the coefficient prime also inverts a generator of the
unique prime above it, with the same localization property. -/
theorem cyclotomicAway_isAway_zetaSubOne (hζ : IsPrimitiveRoot ζ ℓ) :
    IsLocalization.Away (hζ.toInteger - 1) Oaway := by
  let p : 𝓞 K := hζ.toInteger - 1
  let m := ℓ - 1
  have hm : m ≠ 0 := by
    exact (Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt).ne'
  letI : IsLocalization.Away (p ^ m) Oaway :=
    IsLocalization.Away.of_associated (S := Oaway)
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime ℓ hζ).symm
  apply IsLocalization.Away.mk p
  · exact IsLocalization.Away.isUnit_of_dvd (S := Oaway) (p ^ m) (dvd_pow_self p hm)
  · intro a
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj (p ^ m) a
    exact ⟨m * n, r, by simpa only [map_pow, pow_mul] using hr⟩
  · intro a b hab
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (p ^ m) hab
    exact ⟨m * n, by simpa only [pow_mul] using hn⟩

/-- Extension of ideals identifies the class group before and after
inverting the prime conductor. -/
def cyclotomicClassGroupAwayEquiv (hζ : IsPrimitiveRoot ζ ℓ) :
    ClassGroup (𝓞 K) ≃* ClassGroup Oaway := by
  letI : IsDedekindDomain Oaway := cyclotomicLocalization_isDedekindDomain ℓ K
  letI : IsLocalization.Away (hζ.toInteger - 1) Oaway := cyclotomicAway_isAway_zetaSubOne ℓ K hζ
  exact classGroupAwayPrincipalPrimeEquiv (A := Oaway) (hζ.toInteger - 1) hζ.zeta_sub_one_prime'

theorem cyclotomicClassGroupAwayEquiv_apply (hζ : IsPrimitiveRoot ζ ℓ) (x : ClassGroup (𝓞 K)) :
    cyclotomicClassGroupAwayEquiv ℓ K hζ x = ClassGroup.extendedHom (𝓞 K) Oaway x :=
  rfl

#print axioms cyclotomicLocalization_isDedekindDomain
#print axioms cyclotomicAway_isAway_zetaSubOne
#print axioms cyclotomicClassGroupAwayEquiv_apply

end

end K124
