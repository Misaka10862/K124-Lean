import Weight63FixedField
import Mathlib.RingTheory.PowerBasis
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

noncomputable section
namespace K124.Period311
open NumberField
open scoped BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
local instance : Fact (Nat.Prime 311) := ⟨by decide⟩

abbrev Exponent := (ZMod 311)ˣ
def label (j : Fin 5) : ZMod 311 := (17 : ZMod 311) ^ (j.val * 62)
def character (u : Exponent) : ZMod 311 := (u : ZMod 311)^62

def generator : Exponent := Units.mk0 17 (by decide)
theorem character_generator (j : Fin 5) : character (generator ^ j.val) = label j := by
  simp only [character, label, Units.val_pow_eq_pow_val, ← pow_mul]
  rfl

theorem label_injective : Function.Injective label := by
  exact (by decide +kernel : ∀ i j : Fin 5, label i = label j → i = j)

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {311} ℚ K] {ζ : K}

def powerValue (ζ : K) (u : Exponent) := ζ ^ (u : ZMod 311).val

def periodValue (ζ : K) (j : Fin 5) : K :=
  ∑ u : Exponent, if character u = label j then powerValue ζ u else 0

theorem automorphism_powerValue (hζ : IsPrimitiveRoot ζ 311) (σ : Gal(K/ℚ)) (u : Exponent) :
    σ (powerValue ζ u) = powerValue ζ (IsCyclotomicExtension.Rat.galEquivZMod 311 K σ * u) := by
  let w := IsCyclotomicExtension.Rat.galEquivZMod 311 K σ
  have h : σ ζ = ζ^(w : ZMod 311).val :=
    IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 311 K σ hζ.pow_eq_one
  rw [powerValue, map_pow, h, ← pow_mul, powerValue, Units.val_mul, ZMod.val_mul]
  simpa only [← hζ.eq_orderOf] using (pow_mod_orderOf ζ ((w : ZMod 311).val * (u : ZMod 311).val)).symm
  
theorem character_mul (w u : Exponent) : character (w*u) = character w * character u := by
  simp [character, mul_pow]

theorem period_fixed (hζ : IsPrimitiveRoot ζ 311) (j : Fin 5) :
    periodValue ζ j ∈ weight63FixedField 311 K := by
  apply (IntermediateField.mem_fixedField_iff (weight63Subgroup 311 K) _).2
  intro σ hσ
  obtain ⟨w,hw,rfl⟩ := hσ
  change w ^ 62 = 1 at hw
  let g := (IsCyclotomicExtension.Rat.galEquivZMod 311 K).symm w
  have hg : IsCyclotomicExtension.Rat.galEquivZMod 311 K g = w :=
    (IsCyclotomicExtension.Rat.galEquivZMod 311 K).apply_symm_apply w
  have hw1 : character w = 1 := by
    simpa only [character, Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hw
  let f (u : Exponent) := if character u = label j then powerValue ζ u else 0
  change g (∑ u, f u) = ∑ u, f u
  rw [map_sum]
  calc
    _ = ∑ u, f (w*u) := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [f, character_mul, hw1, one_mul, apply_ite g, map_zero,
        automorphism_powerValue hζ, hg]
    _ = ∑ u, f u := Equiv.sum_comp (Equiv.mulLeft w) f

/-- The five integral Gaussian periods, as elements of the actual character field. -/
def period (hζ : IsPrimitiveRoot ζ 311) (j : Fin 5) : weight63FixedField 311 K :=
  ⟨periodValue ζ j, period_fixed hζ j⟩

theorem period_isIntegral (hζ : IsPrimitiveRoot ζ 311) (j : Fin 5) :
    IsIntegral ℤ (period hζ j) := by
  have hv : IsIntegral ℤ (periodValue ζ j) := by
    apply IsIntegral.sum
    intro u _
    split
    · exact (hζ.isIntegral (by decide)).pow _
    · exact isIntegral_zero
  exact (isIntegral_algebraMap_iff (B := K)).1 hv

#print axioms period
#print axioms period_isIntegral
end K124.Period311
