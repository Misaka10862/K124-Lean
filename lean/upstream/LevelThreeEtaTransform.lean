import EtaParabolicTransformation

namespace K124

open Complex
open scoped UpperHalfPlane

set_option maxHeartbeats 1400000

noncomputable section

def scaleThree (z : ℍ) : ℍ :=
  ⟨3 * (z : ℂ), by simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) z.2⟩

@[simp] theorem coe_scaleThree (z : ℍ) : (scaleThree z : ℂ) = 3 * (z : ℂ) := rfl

def levelThreeEta0 (z : ℍ) : ℂ :=
  ModularForm.eta z ^ 9 / ModularForm.eta (scaleThree z) ^ 3

def levelThreeEta1 (z : ℍ) : ℂ :=
  ModularForm.eta (scaleThree z) ^ 9 / ModularForm.eta z ^ 3

private theorem sqrtThreeMul (z : ℂ) : sqrt (3 * z) = sqrt 3 * sqrt z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h₃ : (3 : ℂ) ≠ 0 := by norm_num
  have hlog : log (3 * z) = (Real.log 3 : ℂ) + log z := by
    simpa only [ofReal_ofNat] using log_ofReal_mul (by norm_num : (0 : ℝ) < 3) hz
  have hlog₃ : log (3 : ℂ) = (Real.log 3 : ℂ) := by
    exact ofNat_log.symm
  rw [sqrt_eq_exp (mul_ne_zero h₃ hz), sqrt_eq_exp h₃, sqrt_eq_exp hz, hlog, hlog₃,
    add_div, exp_add]

private theorem etaLowerMultiplierScale (z : ℍ) :
    etaLowerMultiplier 1 (scaleThree z) = etaLowerMultiplier 3 z := by
  have harg : 3 * (-1 / (3 * (z : ℂ)) - 1) = -1 / (z : ℂ) - 3 := by
    field_simp [z.ne_zero]
  simp only [etaLowerMultiplier, coe_scaleThree, Int.cast_one, Int.cast_ofNat]
  rw [← harg, sqrtThreeMul (z : ℂ), sqrtThreeMul (-1 / (3 * (z : ℂ)) - 1)]
  ring

private theorem etaTranslationPhasePow (n : ℤ) (m : ℕ) :
    etaTranslationPhase n ^ m = etaTranslationPhase ((m : ℤ) * n) := by
  unfold etaTranslationPhase
  rw [← exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem etaTranslationPhaseNeZero (n : ℤ) : etaTranslationPhase n ≠ 0 :=
  exp_ne_zero _

private theorem etaTranslationPhasePeriod (n : ℤ) :
    etaTranslationPhase (n + 24) = etaTranslationPhase n := by
  unfold etaTranslationPhase
  rw [show (2 * (Real.pi : ℂ) * I * (↑(n + 24) : ℂ) / 24) =
    2 * (Real.pi : ℂ) * I * n / 24 + 2 * (Real.pi : ℂ) * I by push_cast; ring, exp_add]
  have h := exp_int_mul_two_pi_mul_I 1
  simp only [Int.cast_one, one_mul] at h
  rw [h, mul_one]

private theorem etaRatioTransform {a b m x y d : ℂ} (hb : b ≠ 0) (hy : y ≠ 0)
    (hphase : a ^ 9 = b ^ 3) (hm : m ^ 2 = d) :
    (a * m * x) ^ 9 / (b * m * y) ^ 3 = d ^ 3 * (x ^ 9 / y ^ 3) := by
  subst d
  by_cases hz : m = 0
  · simp [hz]
  simp only [mul_pow, hphase]
  field_simp

theorem levelThreeEta0Translate (z : ℍ) :
    ModularForm.eta ((z : ℂ) + 1) ^ 9 / ModularForm.eta (3 * ((z : ℂ) + 1)) ^ 3 =
      levelThreeEta0 z := by
  have h : (3 : ℂ) * ((z : ℂ) + 1) = (3 : ℂ) * (z : ℂ) + ((3 : ℤ) : ℂ) := by
    push_cast
    ring
  rw [h, show (z : ℂ) + 1 = (z : ℂ) + ((1 : ℤ) : ℂ) by norm_num,
    etaIntegralShift, etaIntegralShift, levelThreeEta0, coe_scaleThree]
  simpa only [mul_one, one_pow, one_mul, coe_scaleThree] using etaRatioTransform (m := 1) (d := 1)
    (etaTranslationPhaseNeZero 3) (ModularForm.eta_ne_zero (scaleThree z).2)
    (by rw [etaTranslationPhasePow, etaTranslationPhasePow]; rfl) (one_pow 2)

theorem levelThreeEta1Translate (z : ℍ) :
    ModularForm.eta (3 * ((z : ℂ) + 1)) ^ 9 / ModularForm.eta ((z : ℂ) + 1) ^ 3 =
      levelThreeEta1 z := by
  have h : (3 : ℂ) * ((z : ℂ) + 1) = (3 : ℂ) * (z : ℂ) + ((3 : ℤ) : ℂ) := by
    push_cast
    ring
  rw [h, show (z : ℂ) + 1 = (z : ℂ) + ((1 : ℤ) : ℂ) by norm_num,
    etaIntegralShift, etaIntegralShift, levelThreeEta1, coe_scaleThree]
  have hphase : etaTranslationPhase 3 ^ 9 = etaTranslationPhase 1 ^ 3 := by
    rw [etaTranslationPhasePow, etaTranslationPhasePow]
    exact etaTranslationPhasePeriod 3
  simpa only [mul_one, one_pow, one_mul] using
    (etaRatioTransform (m := 1) (d := 1) (etaTranslationPhaseNeZero 1)
      (ModularForm.eta_ne_zero z.2) hphase (one_pow 2))

private theorem levelThreeLowerOnScaled (z : ℍ) :
    3 * ((z : ℂ) / (3 * (z : ℂ) + 1)) =
      (scaleThree z : ℂ) / ((1 : ℂ) * (scaleThree z : ℂ) + 1) := by
  rw [coe_scaleThree, one_mul, mul_div_assoc]

private theorem etaLowerOne (z : ℍ) :
    ModularForm.eta ((z : ℂ) / ((1 : ℂ) * (z : ℂ) + 1)) =
      etaTranslationPhase (-1) * etaLowerMultiplier 1 z * ModularForm.eta z := by
  simpa only [Int.cast_one] using etaLowerParabolicTransform 1 z

private theorem etaLowerThree (z : ℍ) :
    ModularForm.eta ((z : ℂ) / (3 * (z : ℂ) + 1)) =
      etaTranslationPhase (-3) * etaLowerMultiplier 3 z * ModularForm.eta z := by
  simpa only [Int.cast_ofNat] using etaLowerParabolicTransform 3 z

theorem levelThreeEta0Lower (z : ℍ) :
    ModularForm.eta ((z : ℂ) / (3 * (z : ℂ) + 1)) ^ 9 /
      ModularForm.eta (3 * ((z : ℂ) / (3 * (z : ℂ) + 1))) ^ 3 =
      (3 * (z : ℂ) + 1) ^ 3 * levelThreeEta0 z := by
  rw [levelThreeLowerOnScaled, etaLowerOne (scaleThree z), etaLowerMultiplierScale,
    etaLowerThree z, levelThreeEta0]
  have hphase : etaTranslationPhase (-3) ^ 9 = etaTranslationPhase (-1) ^ 3 := by
    rw [etaTranslationPhasePow, etaTranslationPhasePow]
    exact (etaTranslationPhasePeriod (-27)).symm
  exact etaRatioTransform (etaTranslationPhaseNeZero (-1)) (ModularForm.eta_ne_zero (scaleThree z).2)
    hphase (by simpa only [Int.cast_ofNat] using etaLowerMultiplierSquared 3 z)

theorem levelThreeEta1Lower (z : ℍ) :
    ModularForm.eta (3 * ((z : ℂ) / (3 * (z : ℂ) + 1))) ^ 9 /
      ModularForm.eta ((z : ℂ) / (3 * (z : ℂ) + 1)) ^ 3 =
      (3 * (z : ℂ) + 1) ^ 3 * levelThreeEta1 z := by
  rw [levelThreeLowerOnScaled, etaLowerOne (scaleThree z), etaLowerMultiplierScale,
    etaLowerThree z, levelThreeEta1]
  exact etaRatioTransform (etaTranslationPhaseNeZero (-3)) (ModularForm.eta_ne_zero z.2)
    (by rw [etaTranslationPhasePow, etaTranslationPhasePow]; rfl)
    (by simpa only [Int.cast_ofNat] using etaLowerMultiplierSquared 3 z)

#print axioms levelThreeEta0Translate
#print axioms levelThreeEta1Translate
#print axioms levelThreeEta0Lower
#print axioms levelThreeEta1Lower

end

end K124
