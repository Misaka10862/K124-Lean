import LevelThreeEtaTransform
import Mathlib.NumberTheory.ModularForms.QExpansion

namespace K124

open Complex Filter Function
open UpperHalfPlane hiding I
open scoped Topology

noncomputable section

def etaEulerBody (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

def levelThreeEta0Q (q : ℂ) : ℂ := etaEulerBody q ^ 9 / etaEulerBody (q ^ 3) ^ 3

def levelThreeEta1Q (q : ℂ) : ℂ := q * etaEulerBody (q ^ 3) ^ 9 / etaEulerBody q ^ 3

private theorem qParamScaleThree (h : ℝ) (z : ℍ) :
    Periodic.qParam h (scaleThree z) = Periodic.qParam h z ^ (3 : ℕ) := by
  simp only [coe_scaleThree, Periodic.qParam, ← exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem qParamTwentyFourPow (z : ℍ) : Periodic.qParam 24 z ^ (24 : ℕ) =
    Periodic.qParam 1 z := by
  simp only [Periodic.qParam, ofReal_one, div_one, ← exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem etaInQ (z : ℍ) : ModularForm.eta z =
    Periodic.qParam 24 z * etaEulerBody (Periodic.qParam 1 z) := rfl

theorem levelThreeEta0AtQ (z : ℍ) : levelThreeEta0 z = levelThreeEta0Q (Periodic.qParam 1 z) := by
  have hp := Periodic.qParam_ne_zero (h := 24) (z : ℂ)
  have hE : etaEulerBody ((Periodic.qParam 1 (z : ℂ)) ^ 3) ≠ 0 := by
    rw [← qParamScaleThree]
    exact ModularForm.eta_tprod_ne_zero (scaleThree z).2
  rw [levelThreeEta0, etaInQ, etaInQ (scaleThree z), qParamScaleThree 24, qParamScaleThree 1,
    levelThreeEta0Q]
  field_simp

theorem levelThreeEta1AtQ (z : ℍ) : levelThreeEta1 z = levelThreeEta1Q (Periodic.qParam 1 z) := by
  have hp := Periodic.qParam_ne_zero (h := 24) (z : ℂ)
  have hE : etaEulerBody (Periodic.qParam 1 (z : ℂ)) ≠ 0 := ModularForm.eta_tprod_ne_zero z.2
  rw [levelThreeEta1, etaInQ, etaInQ z, qParamScaleThree 24, qParamScaleThree 1,
    levelThreeEta1Q, ← qParamTwentyFourPow]
  field_simp

@[simp] theorem etaEulerBody_zero : etaEulerBody 0 = 1 := by simp [etaEulerBody]

theorem etaEulerBodyAnalytic : AnalyticAt ℂ etaEulerBody 0 :=
  ModularForm.differentiableOn_tprod_one_sub_pow.analyticAt
    (Metric.ball_mem_nhds _ zero_lt_one)

private theorem etaEulerBodyCubeAnalytic : AnalyticAt ℂ (fun q : ℂ => etaEulerBody (q ^ 3)) 0 := by
  have hp : AnalyticAt ℂ (fun q : ℂ => q ^ 3) 0 := by fun_prop
  exact etaEulerBodyAnalytic.comp_of_eq hp (by simp)

theorem levelThreeEta0QAnalytic : AnalyticAt ℂ levelThreeEta0Q 0 := by
  exact (etaEulerBodyAnalytic.pow 9).div (etaEulerBodyCubeAnalytic.pow 3) (by simp)

theorem levelThreeEta1QAnalytic : AnalyticAt ℂ levelThreeEta1Q 0 := by
  exact (analyticAt_id.mul (etaEulerBodyCubeAnalytic.pow 9)).div
    (etaEulerBodyAnalytic.pow 3) (by simp)

theorem levelThreeEta0AtInfty : Tendsto levelThreeEta0 atImInfty (𝓝 1) := by
  rw [show levelThreeEta0 = (fun z : ℍ => levelThreeEta0Q (Periodic.qParam 1 z)) from
    funext levelThreeEta0AtQ]
  simpa [levelThreeEta0Q, Function.comp_def] using! levelThreeEta0QAnalytic.continuousAt.tendsto.comp
    (UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one)

theorem levelThreeEta1AtInfty : Tendsto levelThreeEta1 atImInfty (𝓝 0) := by
  rw [show levelThreeEta1 = (fun z : ℍ => levelThreeEta1Q (Periodic.qParam 1 z)) from
    funext levelThreeEta1AtQ]
  simpa [levelThreeEta1Q, Function.comp_def] using! levelThreeEta1QAnalytic.continuousAt.tendsto.comp
    (UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one)

#print axioms levelThreeEta0AtQ
#print axioms levelThreeEta1AtQ
#print axioms levelThreeEta0AtInfty
#print axioms levelThreeEta1AtInfty

end

end K124
