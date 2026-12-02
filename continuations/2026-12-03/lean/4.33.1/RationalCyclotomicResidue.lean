import RationalCyclotomicActionCore
import ResidualSelmerCharacterCore

namespace K124

noncomputable section

open Formalism.ConjugateSelfDual ReciprocityTheory.Gal

def residualTwistOnUnits (ℓ : ℕ) (e : ℕ) : (ZMod ℓ)ˣ →* ZMod ℓ where
  toFun a := ((a ^ (-(e : ℤ)) : (ZMod ℓ)ˣ) : ZMod ℓ)
  map_one' := by rw [one_zpow, Units.val_one]
  map_mul' a b := by rw [mul_zpow, Units.val_mul]

theorem residualSelmerCharacter_eq_residueTwist
    (Ω : Type) [Field Ω] [CharZero Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (e : ℕ) (g : Ω ≃ₐ[ℚ] Ω) :
    residualSelmerCharacter Ω ℓ e g = residualTwistOnUnits ℓ e (rationalCyclotomicResidue Ω ℓ g) := by
  let f : ℤ_[ℓ]ˣ →* (ZMod ℓ)ˣ := Units.map (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ).toMonoidHom
  exact congrArg (fun a : (ZMod ℓ)ˣ => (a : ZMod ℓ))
    (map_zpow f (cycZ ℚ Ω ℓ g) (-(e : ℤ)))

theorem rationalCyclotomicResidue_continuous
    (Ω : Type) [Field Ω] [CharZero Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    [TopologicalSpace (ZMod ℓ)] :
    Continuous (rationalCyclotomicResidue Ω ℓ) := by
  have hRed : Continuous (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) := by
    rw [continuous_def]
    intro U _
    rw [Metric.isOpen_iff]
    intro x hx
    have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
    refine ⟨(ℓ : ℝ) ^ (-(1 : ℤ)), zpow_pos hℓ _, fun y hy => ?_⟩
    change PadicInt.toZMod y ∈ U
    have hClose := (Metric.mem_ball.mp hy).le
    rw [dist_eq_norm] at hClose
    have hMem := (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) 1).mp hClose
    rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, sub_eq_zero] at hMem
    rwa [hMem]
  have hUnits : Continuous (Units.map (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ).toMonoidHom) :=
    hRed.units_map _
  exact hUnits.comp (continuous_cycZ ℚ Ω ℓ)

#print axioms residualSelmerCharacter_eq_residueTwist
#print axioms rationalCyclotomicResidue_surjective
#print axioms rationalCyclotomicResidue_continuous

end

end K124
