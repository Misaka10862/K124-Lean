import LevelThreeEtaExpansion
import Mathlib.NumberTheory.ModularForms.SlashActions

namespace K124

open Complex Filter Function
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Topology

noncomputable section

def divideThree (z : ℍ) : ℍ :=
  ⟨(3 : ℂ)⁻¹ * (z : ℂ), by
    have h : (3 : ℂ)⁻¹ = ((3 : ℝ)⁻¹ : ℂ) := by norm_num
    rw [h]
    simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3⁻¹) z.2⟩

@[simp] theorem coe_divideThree (z : ℍ) : (divideThree z : ℂ) = (3 : ℂ)⁻¹ * (z : ℂ) := rfl

@[simp] theorem scaleThree_divideThree (z : ℍ) : scaleThree (divideThree z) = z := by
  rw [UpperHalfPlane.ext_iff, coe_scaleThree, coe_divideThree, ← mul_assoc,
    mul_inv_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), one_mul]

private theorem sqrtPositiveMul {r : ℝ} (hr : 0 < r) (z : ℂ) :
    sqrt ((r : ℂ) * z) = sqrt r * sqrt z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [sqrt_eq_exp (mul_ne_zero hr' hz), sqrt_eq_exp hr', sqrt_eq_exp hz,
    log_ofReal_mul hr hz, ← ofReal_log hr.le, add_div, exp_add]

private theorem sqrtSquare (z : ℂ) : sqrt z ^ (2 : ℕ) = z := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

private theorem sqrtNeZero {z : ℂ} (hz : z ≠ 0) : sqrt z ≠ 0 := by
  intro he
  apply hz
  simpa [he] using (sqrtSquare z).symm

private theorem etaAtS (z : ℍ) :
    ModularForm.eta (ModularGroup.S • z : ℍ) = (sqrt I)⁻¹ * (sqrt z * ModularForm.eta z) := by
  rw [modular_S_smul]
  change ModularForm.eta (-(z : ℂ))⁻¹ = _
  simpa only [neg_div, one_div, inv_neg, Function.comp_apply, Pi.smul_apply,
    Pi.mul_apply, smul_eq_mul] using ModularForm.eta_comp_eq_csqrt_I_inv z.2

private theorem etaAtScaledS (z : ℍ) :
    ModularForm.eta (scaleThree (ModularGroup.S • z)) =
      ((sqrt I)⁻¹ * sqrt (z : ℂ)) * (ModularForm.eta (divideThree z) / sqrt 3) := by
  have hScale : scaleThree (ModularGroup.S • z) = ModularGroup.S • divideThree z := by
    rw [UpperHalfPlane.ext_iff, modular_S_smul, modular_S_smul, coe_scaleThree]
    change 3 * (-(z : ℂ))⁻¹ = (-(↑(divideThree z) : ℂ))⁻¹
    simp [mul_comm, mul_inv_rev]
  have hs : sqrt (z : ℂ) = sqrt 3 * sqrt (divideThree z : ℂ) := by
    have h := sqrtPositiveMul (by norm_num : (0 : ℝ) < 3) (divideThree z : ℂ)
    simpa only [ofReal_ofNat, ← coe_scaleThree, scaleThree_divideThree] using h
  rw [hScale, etaAtS, hs]
  field_simp [sqrtNeZero (by norm_num : (3 : ℂ) ≠ 0)]

theorem levelThreeEta0SlashS : (levelThreeEta0 ∣[(3 : ℤ)] ModularGroup.S) =
    ((sqrt I)⁻¹ ^ (6 : ℕ) * sqrt 3 ^ (3 : ℕ)) • (levelThreeEta1 ∘ divideThree) := by
  ext z : 1
  have hp : sqrt (z : ℂ) ^ (6 : ℕ) = (z : ℂ) ^ (3 : ℕ) := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sqrtSquare]
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, levelThreeEta0, etaAtS, etaAtScaledS]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, levelThreeEta1, scaleThree_divideThree]
  rw [show (z : ℂ) ^ (-(3 : ℤ)) = ((z : ℂ) ^ (3 : ℕ))⁻¹ by simp, ← hp]
  field_simp [sqrtNeZero z.ne_zero, sqrtNeZero I_ne_zero, sqrtNeZero (by norm_num : (3 : ℂ) ≠ 0),
    ModularForm.eta_ne_zero (divideThree z).2]

theorem levelThreeEta1SlashS : (levelThreeEta1 ∣[(3 : ℤ)] ModularGroup.S) =
    ((sqrt I)⁻¹ ^ (6 : ℕ) / sqrt 3 ^ (9 : ℕ)) • (levelThreeEta0 ∘ divideThree) := by
  ext z : 1
  have hp : sqrt (z : ℂ) ^ (6 : ℕ) = (z : ℂ) ^ (3 : ℕ) := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sqrtSquare]
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, levelThreeEta1, etaAtS, etaAtScaledS]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, levelThreeEta0, scaleThree_divideThree]
  rw [show (z : ℂ) ^ (-(3 : ℤ)) = ((z : ℂ) ^ (3 : ℕ))⁻¹ by simp, ← hp]
  field_simp [sqrtNeZero z.ne_zero, sqrtNeZero I_ne_zero, sqrtNeZero (by norm_num : (3 : ℂ) ≠ 0),
    ModularForm.eta_ne_zero z.2]

private theorem qParamDivideThree (z : ℍ) : Periodic.qParam 1 (divideThree z) = Periodic.qParam 3 z := by
  simp only [Periodic.qParam, coe_divideThree, ofReal_one, div_one, ofReal_ofNat]
  congr 1
  ring

theorem levelThreeEta0ZeroAtCuspZero :
    IsZeroAtImInfty (levelThreeEta0 ∣[(3 : ℤ)] ModularGroup.S) := by
  rw [levelThreeEta0SlashS]
  have h : Tendsto (levelThreeEta1 ∘ divideThree) atImInfty (𝓝 0) := by
    have he : (levelThreeEta1 ∘ divideThree) =
        fun z : ℍ => levelThreeEta1Q (Periodic.qParam 3 z) := by
      funext z
      rw [Function.comp_apply, levelThreeEta1AtQ, qParamDivideThree]
    rw [he]
    simpa [levelThreeEta1Q, Function.comp_def] using
      levelThreeEta1QAnalytic.continuousAt.tendsto.comp (qParam_tendsto_atImInfty (by norm_num : 0 < (3 : ℝ)))
  exact (show IsZeroAtImInfty (levelThreeEta1 ∘ divideThree) from h).smul _

theorem levelThreeEta1BoundedAtCuspZero :
    IsBoundedAtImInfty (levelThreeEta1 ∣[(3 : ℤ)] ModularGroup.S) := by
  rw [levelThreeEta1SlashS]
  have h : Tendsto (levelThreeEta0 ∘ divideThree) atImInfty (𝓝 1) := by
    have he : (levelThreeEta0 ∘ divideThree) =
        fun z : ℍ => levelThreeEta0Q (Periodic.qParam 3 z) := by
      funext z
      rw [Function.comp_apply, levelThreeEta0AtQ, qParamDivideThree]
    rw [he]
    simpa [levelThreeEta0Q, Function.comp_def] using
      levelThreeEta0QAnalytic.continuousAt.tendsto.comp (qParam_tendsto_atImInfty (by norm_num : 0 < (3 : ℝ)))
  change Asymptotics.IsBigO atImInfty
    (fun z : ℍ => ((sqrt I)⁻¹ ^ (6 : ℕ) / sqrt 3 ^ (9 : ℕ)) * (levelThreeEta0 ∘ divideThree) z)
    (fun _ => (1 : ℝ))
  exact (h.const_mul _).isBigO_one ℝ

#print axioms levelThreeEta0SlashS
#print axioms levelThreeEta1SlashS
#print axioms levelThreeEta0ZeroAtCuspZero
#print axioms levelThreeEta1BoundedAtCuspZero

end

end K124
