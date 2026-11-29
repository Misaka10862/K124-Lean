import LevelThreeCuspConstruction
import LevelThreeCuspNorm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.PowerSeries.Order

namespace K124

open UpperHalfPlane Filter Function
open scoped Topology ModularForm

noncomputable section

/-- A holomorphic expression in the actual q-parameter supplies the Taylor
coefficients of the cusp function. -/
theorem qExpansionCoeffOfAnalyticProfile {h : ℝ} {f : ℍ → ℂ} {F : ℂ → ℂ}
    (hh : 0 < h) (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (hperiod : Periodic (f ∘ ofComplex) h) (hF : AnalyticAt ℂ F 0)
    (he : ∀ z : ℍ, f z = F (Periodic.qParam h z)) (n : ℕ) :
    (qExpansion h f).coeff n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n F 0 := by
  have hlim : Tendsto f atImInfty (𝓝 (F 0)) := by
    rw [show f = F ∘ (fun z : ℍ => Periodic.qParam h z) from funext he]
    exact hF.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)
  have hnear : cuspFunction h f =ᶠ[𝓝 0] F := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    by_cases h0 : q = 0
    · subst q
      rw [cuspFunction_apply_zero hh hf hperiod]
      exact hlim.limUnder_eq
    · have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
      let τ : ℍ := ⟨Periodic.invQParam h q, Periodic.im_invQParam_pos_of_norm_lt_one hh hq' h0⟩
      have hτ : Periodic.qParam h (τ : ℂ) = q := Periodic.qParam_right_inv hh.ne' h0
      rw [← hτ, eq_cuspFunction τ hh.ne' hperiod, he]
  rw [qExpansion_coeff, hnear.iteratedDeriv_eq n]

private theorem etaQDerivativeOne : deriv levelThreeEta1Q 0 = 1 := by
  let G := fun q : ℂ => etaEulerBody (q ^ 3) ^ 9 / etaEulerBody q ^ 3
  have hCube : AnalyticAt ℂ (fun q : ℂ => etaEulerBody (q ^ 3)) 0 := by
    have hp : AnalyticAt ℂ (fun q : ℂ => q ^ 3) 0 := by fun_prop
    exact etaEulerBodyAnalytic.comp_of_eq hp (by simp)
  have hG : AnalyticAt ℂ G 0 := (hCube.pow 9).div (etaEulerBodyAnalytic.pow 3) (by simp)
  rw [show levelThreeEta1Q = fun q => id q * G q by funext q; simp [levelThreeEta1Q, G, mul_div_assoc]]
  rw [deriv_fun_mul differentiableAt_id hG.differentiableAt]
  simp [G]

theorem levelThreeEta0ConstantCoeff : (qExpansion 1 levelThreeEta0Modular).coeff 0 = 1 := by
  rw [qExpansionCoeffOfAnalyticProfile zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero levelThreeEta0Modular zero_lt_one
      one_mem_levelThreePeriods)
    (SlashInvariantFormClass.periodic_comp_ofComplex levelThreeEta0Modular one_mem_levelThreePeriods)
    levelThreeEta0QAnalytic levelThreeEta0AtQ]
  simp [levelThreeEta0Q]

theorem levelThreeEta1ConstantCoeff : (qExpansion 1 levelThreeEta1Modular).coeff 0 = 0 := by
  rw [qExpansionCoeffOfAnalyticProfile zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero levelThreeEta1Modular zero_lt_one
      one_mem_levelThreePeriods)
    (SlashInvariantFormClass.periodic_comp_ofComplex levelThreeEta1Modular one_mem_levelThreePeriods)
    levelThreeEta1QAnalytic levelThreeEta1AtQ]
  simp [levelThreeEta1Q]

theorem levelThreeEta1FirstCoeff : (qExpansion 1 levelThreeEta1Modular).coeff 1 = 1 := by
  rw [qExpansionCoeffOfAnalyticProfile zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero levelThreeEta1Modular zero_lt_one
      one_mem_levelThreePeriods)
    (SlashInvariantFormClass.periodic_comp_ofComplex levelThreeEta1Modular one_mem_levelThreePeriods)
    levelThreeEta1QAnalytic levelThreeEta1AtQ]
  simp [iteratedDeriv_one, etaQDerivativeOne]

theorem levelThreeEta0Order : (qExpansion 1 levelThreeEta0Modular).order = 0 := by
  apply le_antisymm _ zero_le
  simpa using PowerSeries.order_le 0 (by rw [levelThreeEta0ConstantCoeff]; exact one_ne_zero)

theorem levelThreeEta1Order : (qExpansion 1 levelThreeEta1Modular).order = 1 := by
  apply (PowerSeries.order_eq_nat (n := 1)).mpr
  refine ⟨by rw [levelThreeEta1FirstCoeff]; exact one_ne_zero, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  exact levelThreeEta1ConstantCoeff

#print axioms qExpansionCoeffOfAnalyticProfile
#print axioms levelThreeEta0Order
#print axioms levelThreeEta1Order

end

end K124
