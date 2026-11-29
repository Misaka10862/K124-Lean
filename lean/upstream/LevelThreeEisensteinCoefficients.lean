import LevelThreeEisensteinWeightTwo
import LevelThreeCuspNorm

namespace K124

open UpperHalfPlane hiding σ I
open Complex Function EisensteinSeries
open scoped ArithmeticFunction.sigma ModularForm

noncomputable section

private def e2Coeff (n : ℕ) : ℤ := if n = 0 then 1 else -24 * (σ 1 n : ℤ)

private def e2ScaledCoeff (n : ℕ) : ℤ := if 3 ∣ n then e2Coeff (n / 3) else 0

def levelThreeEisensteinTwoCoeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else 12 * (σ 1 n : ℤ) - if 3 ∣ n then 36 * (σ 1 (n / 3) : ℤ) else 0

private theorem qParamLevelThreeScaling (z : ℍ) :
    Periodic.qParam 1 (scaleThree z) = Periodic.qParam 1 z ^ (3 : ℕ) := by
  simp only [coe_scaleThree, Periodic.qParam, ← exp_nat_mul, ofReal_one, div_one]
  congr 1
  push_cast
  ring

private theorem hasSumE2WithIntegerCoeffs (z : ℍ) :
    HasSum (fun n => (e2Coeff n : ℂ) * Periodic.qParam 1 z ^ n) (E2 z) := by
  apply (hasSum_qExpansion_E2 (z := z)).congr_fun
  intro n
  by_cases hz : n = 0 <;> simp [e2Coeff, hz, Periodic.qParam, smul_eq_mul]

private theorem hasSumScaledE2 (z : ℍ) :
    HasSum (fun n => (e2ScaledCoeff n : ℂ) * Periodic.qParam 1 z ^ n) (E2 (scaleThree z)) := by
  let g : ℕ → ℕ := fun n => 3 * n
  have inj : Injective g := by intro a b hab; dsimp [g] at hab; omega
  have hOut (n : ℕ) (hn : n ∉ Set.range g) :
      (e2ScaledCoeff n : ℂ) * Periodic.qParam 1 z ^ n = 0 := by
    have hn' : ¬ 3 ∣ n := by
      rintro ⟨a, rfl⟩
      exact hn ⟨a, rfl⟩
    simp [e2ScaledCoeff, hn']
  apply (inj.hasSum_iff hOut).mp
  have h := hasSumE2WithIntegerCoeffs (scaleThree z)
  rw [qParamLevelThreeScaling z] at h
  simpa only [Function.comp_def, g, e2ScaledCoeff, dvd_mul_right, if_true,
    Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ)), pow_mul] using h

private theorem levelThreeE2LinearCoeff (n : ℕ) :
    (levelThreeEisensteinTwoCoeff n : ℂ) = (3 / 2 : ℂ) * (e2ScaledCoeff n : ℂ) - (1 / 2 : ℂ) * (e2Coeff n : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · norm_num [levelThreeEisensteinTwoCoeff, e2ScaledCoeff, e2Coeff]
  by_cases h : 3 ∣ n
  · have hq : n / 3 ≠ 0 := by obtain ⟨c, hc⟩ := h; omega
    simp only [levelThreeEisensteinTwoCoeff, e2ScaledCoeff, e2Coeff, h, hn0, hq, if_false, if_true]
    push_cast
    ring
  · simp only [levelThreeEisensteinTwoCoeff, e2ScaledCoeff, e2Coeff, h, hn0, if_false]
    push_cast
    ring

private theorem hasSumLevelThreeEisensteinTwo (z : ℍ) :
    HasSum (fun n => (levelThreeEisensteinTwoCoeff n : ℂ) • Periodic.qParam 1 z ^ n)
      (levelThreeEisensteinTwo z) := by
  have h := ((hasSumScaledE2 z).mul_left (3 / 2 : ℂ)).sub ((hasSumE2WithIntegerCoeffs z).mul_left (1 / 2 : ℂ))
  rw [show (3 / 2 : ℂ) * E2 (scaleThree z) - (1 / 2 : ℂ) * E2 z = levelThreeEisensteinTwo z by
    unfold levelThreeEisensteinTwo; ring] at h
  refine h.congr_fun fun n => ?_
  simp only [levelThreeE2LinearCoeff, smul_eq_mul]
  ring

theorem qExpansionLevelThreeEisensteinTwoCoeff (n : ℕ) :
    (qExpansion 1 levelThreeEisensteinTwoModular).coeff n = (levelThreeEisensteinTwoCoeff n : ℂ) :=
  (ModularFormClass.qExpansion_coeff_unique (f := levelThreeEisensteinTwoModular)
    (c := fun m => (levelThreeEisensteinTwoCoeff m : ℂ)) one_pos one_mem_levelThreePeriods
    hasSumLevelThreeEisensteinTwo n).symm

theorem levelThreeEisensteinTwoOrder : (qExpansion 1 levelThreeEisensteinTwoModular).order = 0 := by
  apply le_antisymm _ zero_le
  exact PowerSeries.order_le 0 (by rw [qExpansionLevelThreeEisensteinTwoCoeff]; simp [levelThreeEisensteinTwoCoeff])

#print axioms qExpansionLevelThreeEisensteinTwoCoeff
#print axioms levelThreeEisensteinTwoOrder

end

end K124
