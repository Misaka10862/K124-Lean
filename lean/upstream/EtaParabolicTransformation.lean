import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic.FieldSimp

namespace K124

open Complex Function
open scoped UpperHalfPlane

noncomputable section

def etaTranslationPhase (n : ℤ) : ℂ := exp (2 * (Real.pi : ℂ) * I * n / 24)

private theorem unitQParamIntegralShift (z : ℂ) (n : ℤ) :
    Periodic.qParam 1 (z + n) = Periodic.qParam 1 z := by
  simp only [Periodic.qParam, ofReal_one, div_one, mul_add, exp_add]
  rw [mul_comm (2 * (Real.pi : ℂ) * I) (n : ℂ), exp_int_mul_two_pi_mul_I, mul_one]

/-- The actual eta function transforms under every integral translation. -/
theorem etaIntegralShift (z : ℂ) (n : ℤ) :
    ModularForm.eta (z + n) = etaTranslationPhase n * ModularForm.eta z := by
  simp only [ModularForm.eta, ModularForm.eta_q, unitQParamIntegralShift, etaTranslationPhase]
  simp only [Periodic.qParam]
  rw [show 2 * (Real.pi : ℂ) * I * (z + n) / (24 : ℝ) =
    2 * (Real.pi : ℂ) * I * n / 24 + 2 * (Real.pi : ℂ) * I * z / (24 : ℝ) by push_cast; ring,
    exp_add, mul_assoc]

private theorem etaOfNegativeReciprocal {z : ℂ} (hz : 0 < z.im) :
    ModularForm.eta (-1 / z) = (sqrt I)⁻¹ * (sqrt z * ModularForm.eta z) := by
  exact ModularForm.eta_comp_eq_csqrt_I_inv hz

private theorem complexSqrtSquared (z : ℂ) : sqrt z ^ (2 : ℕ) = z := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

def etaLowerMultiplier (n : ℤ) (z : ℍ) : ℂ :=
  I⁻¹ * (sqrt (-1 / (z : ℂ) - n) * sqrt (z : ℂ))

private theorem lowerParabolicDenominator (n : ℤ) (z : ℍ) :
    (-1 / (z : ℂ) - n) * (z : ℂ) = -((n : ℂ) * (z : ℂ) + 1) := by
  rw [sub_mul, div_mul_cancel₀ _ z.ne_zero]
  ring

theorem etaLowerMultiplierSquared (n : ℤ) (z : ℍ) :
    etaLowerMultiplier n z ^ (2 : ℕ) = (n : ℂ) * (z : ℂ) + 1 := by
  simp only [etaLowerMultiplier, mul_pow, inv_pow, complexSqrtSquared, Complex.I_sq,
    inv_neg, inv_one, lowerParabolicDenominator, neg_mul, one_mul, neg_neg]

/-- The actual eta function under the lower parabolic `z ↦ z/(nz+1)`.
The displayed multiplier has square `nz+1`, so its sign need not be
chosen independently of the two reciprocal transformations. -/
theorem etaLowerParabolicTransform (n : ℤ) (z : ℍ) :
    ModularForm.eta ((z : ℂ) / ((n : ℂ) * (z : ℂ) + 1)) =
      etaTranslationPhase (-n) * etaLowerMultiplier n z * ModularForm.eta z := by
  have hz₁ : 0 < (-1 / (z : ℂ)).im := by
    simpa only [neg_div, one_div, inv_neg] using z.im_inv_neg_coe_pos
  have hz₂ : 0 < (-1 / (z : ℂ) - n).im := by simpa only [sub_im, intCast_im, sub_zero] using hz₁
  have hne : -1 / (z : ℂ) - n ≠ 0 := by
    intro h
    exact hz₂.ne' (by rw [h, zero_im])
  have hinv : (z : ℂ) / ((n : ℂ) * (z : ℂ) + 1) = -1 / (-1 / (z : ℂ) - n) := by
    have he := lowerParabolicDenominator n z
    rw [show (n : ℂ) * (z : ℂ) + 1 = -((-1 / (z : ℂ) - n) * (z : ℂ)) by rw [he, neg_neg]]
    field_simp [hne, z.ne_zero]
  have hshift : ModularForm.eta (-1 / (z : ℂ) - n) =
      etaTranslationPhase (-n) * ((sqrt I)⁻¹ * (sqrt (z : ℂ) * ModularForm.eta z)) := by
    rw [show -1 / (z : ℂ) - n = -1 / (z : ℂ) + ((-n : ℤ) : ℂ) by
      simp only [Int.cast_neg, sub_eq_add_neg], etaIntegralShift, etaOfNegativeReciprocal z.2]
  have hI : (sqrt I)⁻¹ * (sqrt I)⁻¹ = I⁻¹ := by
    rw [← pow_two, inv_pow, complexSqrtSquared]
  rw [hinv, etaOfNegativeReciprocal hz₂, hshift, etaLowerMultiplier]
  calc
    _ = etaTranslationPhase (-n) * (((sqrt I)⁻¹ * (sqrt I)⁻¹) *
        (sqrt (-1 / (z : ℂ) - n) * sqrt (z : ℂ))) * ModularForm.eta z := by ring
    _ = _ := by rw [hI]

#print axioms etaIntegralShift
#print axioms etaLowerMultiplierSquared
#print axioms etaLowerParabolicTransform

end

end K124
