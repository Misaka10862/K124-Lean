import EtaEulerProductCoefficients
import LevelThreeEtaLeadingCoefficients

namespace K124

open Filter Function UpperHalfPlane
open scoped Topology ModularForm

noncomputable section

def taylorSeriesAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

theorem taylorSeriesAtZeroCongr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorSeriesAtZero f = taylorSeriesAtZero g := by
  ext n
  simp only [taylorSeriesAtZero, PowerSeries.coeff_mk, h.iteratedDeriv_eq n]

theorem taylorSeriesAtZeroMul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeriesAtZero (f * g) = taylorSeriesAtZero f * taylorSeriesAtZero g := by
  ext n
  simp only [taylorSeriesAtZero, PowerSeries.coeff_mk, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.mul_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

private theorem taylorSeriesAtZeroOne : taylorSeriesAtZero (1 : ℂ → ℂ) = 1 := by
  ext n
  have hn : iteratedDeriv n (1 : ℂ → ℂ) 0 = if n = 0 then 1 else 0 := by
    simpa [ite_apply] using! iteratedDeriv_const
  simp +contextual [taylorSeriesAtZero, hn]

theorem taylorSeriesAtZeroPow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorSeriesAtZero (f ^ n) = taylorSeriesAtZero f ^ n := by
  induction n with
  | zero => simp only [pow_zero, taylorSeriesAtZeroOne]
  | succ n ih => rw [pow_succ, taylorSeriesAtZeroMul (hf.pow n) hf, ih, pow_succ]

private theorem taylorSeriesAtZeroId : taylorSeriesAtZero (id : ℂ → ℂ) = PowerSeries.X := by
  ext n
  simp +contextual [taylorSeriesAtZero, iteratedDeriv_id, PowerSeries.coeff_X]

def etaEulerTaylor (a : ℕ) : PowerSeries ℂ := taylorSeriesAtZero fun q => etaEulerBody (q ^ a)

theorem etaEulerTaylorCoeff (a : ℕ) (ha : 0 < a) (n : ℕ) :
    (etaEulerTaylor a).coeff n = (etaEulerPartialPolynomial a n).coeff n := by
  rw [etaEulerTaylor, taylorSeriesAtZero, PowerSeries.coeff_mk, etaEulerBodyTaylorOfFiniteProduct ha]

private theorem etaEulerAnalyticOfPower (a : ℕ) (ha : a ≠ 0) :
    AnalyticAt ℂ (fun q => etaEulerBody (q ^ a)) 0 := by
  have hp : AnalyticAt ℂ (fun q : ℂ => q ^ a) 0 := by fun_prop
  exact etaEulerBodyAnalytic.comp_of_eq hp (zero_pow ha)

private theorem etaEulerEventuallyNonzero (a : ℕ) (ha : a ≠ 0) :
    ∀ᶠ q in 𝓝 (0 : ℂ), etaEulerBody (q ^ a) ≠ 0 := by
  have h : etaEulerBody ((0 : ℂ) ^ a) ≠ 0 := by simp [zero_pow ha]
  have hp : ∀ᶠ y : ℂ in 𝓝 (etaEulerBody ((0 : ℂ) ^ a)), y ≠ 0 :=
    IsOpen.mem_nhds isOpen_compl_singleton h
  exact (etaEulerAnalyticOfPower a ha).continuousAt.eventually hp

private theorem eta0Taylor : qExpansion 1 levelThreeEta0Modular = taylorSeriesAtZero levelThreeEta0Q := by
  ext n
  rw [taylorSeriesAtZero, PowerSeries.coeff_mk]
  exact qExpansionCoeffOfAnalyticProfile zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero levelThreeEta0Modular zero_lt_one
      one_mem_levelThreePeriods)
    (SlashInvariantFormClass.periodic_comp_ofComplex levelThreeEta0Modular one_mem_levelThreePeriods)
    levelThreeEta0QAnalytic levelThreeEta0AtQ n

private theorem eta1Taylor : qExpansion 1 levelThreeEta1Modular = taylorSeriesAtZero levelThreeEta1Q := by
  ext n
  rw [taylorSeriesAtZero, PowerSeries.coeff_mk]
  exact qExpansionCoeffOfAnalyticProfile zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero levelThreeEta1Modular zero_lt_one
      one_mem_levelThreePeriods)
    (SlashInvariantFormClass.periodic_comp_ofComplex levelThreeEta1Modular one_mem_levelThreePeriods)
    levelThreeEta1QAnalytic levelThreeEta1AtQ n

theorem levelThreeEta0CoefficientIdentity :
    qExpansion 1 levelThreeEta0Modular * etaEulerTaylor 3 ^ 3 = etaEulerTaylor 1 ^ 9 := by
  let F := fun q : ℂ => etaEulerBody (q ^ (3 : ℕ))
  let G := fun q : ℂ => etaEulerBody (q ^ (1 : ℕ))
  have hF : AnalyticAt ℂ F 0 := etaEulerAnalyticOfPower 3 (by decide)
  have hG : AnalyticAt ℂ G 0 := etaEulerAnalyticOfPower 1 (by decide)
  have hEq : levelThreeEta0Q * F ^ 3 =ᶠ[𝓝 0] G ^ 9 := by
    filter_upwards [etaEulerEventuallyNonzero 3 (by decide)] with q h
    simp only [levelThreeEta0Q, Pi.mul_apply, Pi.pow_apply, F, G, pow_one]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h)
  change qExpansion 1 levelThreeEta0Modular * (taylorSeriesAtZero F) ^ 3 = (taylorSeriesAtZero G) ^ 9
  rw [eta0Taylor, ← taylorSeriesAtZeroPow hF, ← taylorSeriesAtZeroMul levelThreeEta0QAnalytic (hF.pow 3),
    taylorSeriesAtZeroCongr hEq, taylorSeriesAtZeroPow hG]

theorem levelThreeEta1CoefficientIdentity :
    qExpansion 1 levelThreeEta1Modular * etaEulerTaylor 1 ^ 3 = PowerSeries.X * etaEulerTaylor 3 ^ 9 := by
  let F := fun q : ℂ => etaEulerBody (q ^ (3 : ℕ))
  let G := fun q : ℂ => etaEulerBody (q ^ (1 : ℕ))
  have hF : AnalyticAt ℂ F 0 := etaEulerAnalyticOfPower 3 (by decide)
  have hG : AnalyticAt ℂ G 0 := etaEulerAnalyticOfPower 1 (by decide)
  have hEq : levelThreeEta1Q * G ^ 3 =ᶠ[𝓝 0] id * F ^ 9 := by
    filter_upwards [etaEulerEventuallyNonzero 1 (by decide)] with q h
    simp only [levelThreeEta1Q, Pi.mul_apply, Pi.pow_apply, F, G, pow_one, id_eq] at *
    exact div_mul_cancel₀ _ (pow_ne_zero _ h)
  change qExpansion 1 levelThreeEta1Modular * (taylorSeriesAtZero G) ^ 3 =
    PowerSeries.X * (taylorSeriesAtZero F) ^ 9
  rw [eta1Taylor, ← taylorSeriesAtZeroPow hG, ← taylorSeriesAtZeroMul levelThreeEta1QAnalytic (hG.pow 3),
    taylorSeriesAtZeroCongr hEq, taylorSeriesAtZeroMul analyticAt_id (hF.pow 9), taylorSeriesAtZeroId,
    taylorSeriesAtZeroPow hF]

#print axioms etaEulerTaylorCoeff
#print axioms levelThreeEta0CoefficientIdentity
#print axioms levelThreeEta1CoefficientIdentity

end

end K124
