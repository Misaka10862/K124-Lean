import CuspFormFromCertifiedAtlas
import EtaFourierRecurrence

namespace K124

open UpperHalfPlane ModularForm Filter Function
open scoped BigOperators Topology ModularForm

noncomputable section

private def eulerUnit (δ : ℕ) (q : ℂ) : ℂ := etaEulerBody (q ^ δ)

private theorem eulerUnitAnalytic {δ : ℕ} (hδ : 0 < δ) : AnalyticAt ℂ (eulerUnit δ) 0 := by
  apply etaEulerBodyAnalytic.comp_of_eq
  · exact analyticAt_id.pow δ
  · simp [zero_pow hδ.ne']

def etaPositiveUnitProduct {ι : Type*} [Fintype ι] (δ p : ι → ℕ) (q : ℂ) : ℂ :=
  ∏ i, eulerUnit (δ i) q ^ p i

private theorem etaPositiveUnitProductAnalyticAndTaylor {ι : Type*}
    (s : Finset ι) (δ p : ι → ℕ) (hδ : ∀ i, 0 < δ i) :
    AnalyticAt ℂ (fun q => ∏ i ∈ s, eulerUnit (δ i) q ^ p i) 0 ∧
      taylorSeriesAtZero (fun q => ∏ i ∈ s, eulerUnit (δ i) q ^ p i) =
        ∏ i ∈ s, etaEulerTaylor (δ i) ^ p i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨analyticAt_const, ?_⟩
    ext n
    have h : iteratedDeriv n (fun _ : ℂ => (1 : ℂ)) 0 = if n = 0 then 1 else 0 := by
      simpa [ite_apply] using! iteratedDeriv_const
    simp +contextual [taylorSeriesAtZero, h]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have ha := eulerUnitAnalytic (hδ i)
    have he : taylorSeriesAtZero (fun q => eulerUnit (δ i) q ^ p i) = etaEulerTaylor (δ i) ^ p i :=
      taylorSeriesAtZeroPow ha (p i)
    refine ⟨(ha.pow (p i)).mul ih.1, ?_⟩
    change taylorSeriesAtZero
      (eulerUnit (δ i) ^ p i * (fun q => ∏ j ∈ s, eulerUnit (δ j) q ^ p j)) = _
    rw [taylorSeriesAtZeroMul (ha.pow (p i)) ih.1, ih.2]
    exact congrArg (fun a => a * ∏ j ∈ s, etaEulerTaylor (δ j) ^ p j) he

theorem etaFactorSeriesOfFn {d : ℕ} (δ p : Fin d → ℕ) :
    etaFactorSeries (List.ofFn fun i => (δ i, p i)) = ∏ i, etaEulerTaylor (δ i) ^ p i := by
  induction d with
  | zero => simp [etaFactorSeries]
  | succ d ih =>
    rw [List.ofFn_succ, etaFactorSeries, Fin.prod_univ_succ]
    rw [ih (fun j => δ j.succ) (fun j => p j.succ)]

theorem etaFactorSeriesConstant {factors : List (ℕ × ℕ)}
    (h : ∀ f ∈ factors, 0 < f.1) : (etaFactorSeries factors).coeff 0 = 1 := by
  induction factors with
  | nil => simp [etaFactorSeries]
  | cons f fs ih =>
    rcases f with ⟨a, r⟩
    have ha := h (a, r) (List.mem_cons_self ..)
    have hEuler : (etaEulerTaylor a).constantCoeff = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, etaEulerTaylorCoeff a ha]
      simp [etaEulerPartialPolynomial]
    have hRest := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    rw [etaFactorSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
      hEuler, one_pow, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hRest]

private theorem qTwentyFourPowAtInfinity (z : ℂ) :
    Periodic.qParam 24 z ^ (24 : ℕ) = Periodic.qParam 1 z := by
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem etaDilationAtInfinity (δ : ℕ) (z : ℍ) :
    eta ((δ : ℂ) * z) =
      Periodic.qParam 24 (z : ℂ) ^ δ * eulerUnit δ (Periodic.qParam 1 (z : ℂ)) := by
  have hScale (w : ℝ) :
      Periodic.qParam w ((δ : ℂ) * (z : ℂ)) = Periodic.qParam w (z : ℂ) ^ δ := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    ring
  change Periodic.qParam 24 ((δ : ℂ) * z) * etaEulerBody (Periodic.qParam 1 ((δ : ℂ) * z)) = _
  rw [hScale 24, hScale 1, eulerUnit]

private theorem dilatedEtaProductAtInfinity {ι : Type*} [Fintype ι] (δ : ι → ℕ) (r : ι → ℤ) (z : ℍ) :
    dilatedEtaProduct (fun i => (δ i : ℤ)) r z =
      Periodic.qParam 24 (z : ℂ) ^ (∑ i, (δ i : ℤ) * r i) *
        ∏ i, eulerUnit (δ i) (Periodic.qParam 1 (z : ℂ)) ^ r i := by
  let q := Periodic.qParam 24 (z : ℂ)
  have h (i : ι) : eta (((δ i : ℤ) : ℂ) * z) ^ r i =
      q ^ ((δ i : ℤ) * r i) * eulerUnit (δ i) (Periodic.qParam 1 (z : ℂ)) ^ r i := by
    rw [Int.cast_natCast, etaDilationAtInfinity, mul_zpow, zpow_mul, zpow_natCast]
  simp only [dilatedEtaProduct]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, zpowProductOfSum _ (Periodic.qParam_ne_zero _)]

private theorem eulerUnitNonzeroAtQ {δ : ℕ} (hδ : 0 < δ) (z : ℍ) :
    eulerUnit δ (Periodic.qParam 1 (z : ℂ)) ≠ 0 := by
  intro h
  have hScale : 0 < (δ : ℤ) := by exact_mod_cast hδ
  let τ := etaCuspAffine (δ : ℤ) 0 1 hScale (by decide) z
  have he : (τ : ℂ) = (δ : ℂ) * z := by simp [τ, coe_etaCuspAffine]
  have h₁ : eta (τ : ℂ) ≠ 0 := eta_ne_zero τ.2
  rw [he, etaDilationAtInfinity, h, mul_zero] at h₁
  exact h₁ rfl

private theorem dilatedEtaProductStepAtQ {ι : Type*} [Fintype ι]
    (δ p d : ι → ℕ) (r s : ι → ℤ) (hδ : ∀ i, 0 < δ i)
    (hs : ∀ i, s i = r i + (p i : ℤ) - (d i : ℤ))
    (hfreq : (∑ i, (δ i : ℤ) * s i) = (∑ i, (δ i : ℤ) * r i) + 24)
    (z : ℍ) :
    let q := Periodic.qParam 1 (z : ℂ)
    dilatedEtaProduct (fun i => (δ i : ℤ)) s z * etaPositiveUnitProduct δ d q =
      q * (dilatedEtaProduct (fun i => (δ i : ℤ)) r z * etaPositiveUnitProduct δ p q) := by
  let q := Periodic.qParam 1 (z : ℂ)
  let Q := Periodic.qParam 24 (z : ℂ)
  let E (i : ι) := eulerUnit (δ i) q
  have hQ : Q ≠ 0 := Periodic.qParam_ne_zero _
  have hE (i : ι) : E i ≠ 0 := eulerUnitNonzeroAtQ (hδ i) z
  have hprod (i : ι) : E i ^ s i * E i ^ d i = E i ^ r i * E i ^ p i := by
    calc
      _ = E i ^ (s i + (d i : ℤ)) := by rw [zpow_add₀ (hE i), zpow_natCast]
      _ = E i ^ (r i + (p i : ℤ)) := by rw [show s i + (d i : ℤ) = r i + (p i : ℤ) by rw [hs i]; ring]
      _ = _ := by rw [zpow_add₀ (hE i), zpow_natCast]
  change _ * etaPositiveUnitProduct δ d q = q * (_ * etaPositiveUnitProduct δ p q)
  rw [dilatedEtaProductAtInfinity δ s z, dilatedEtaProductAtInfinity δ r z]
  change Q ^ (∑ i, (δ i : ℤ) * s i) * (∏ i, E i ^ s i) * (∏ i, E i ^ d i) =
      q * (Q ^ (∑ i, (δ i : ℤ) * r i) * (∏ i, E i ^ r i) * (∏ i, E i ^ p i))
  rw [hfreq, zpow_add₀ hQ]
  have hQ24 : Q ^ (24 : ℤ) = q := by
    change Periodic.qParam 24 (z : ℂ) ^ (24 : ℕ) = Periodic.qParam 1 (z : ℂ)
    exact qTwentyFourPowAtInfinity (z : ℂ)
  have hProd : (∏ i, E i ^ s i) * (∏ i, E i ^ d i) =
      (∏ i, E i ^ r i) * (∏ i, E i ^ p i) := by
    simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => hprod i)
  rw [hQ24, mul_assoc (Q ^ _ * q), hProd]
  ring

/-- The recurrence between two actual dilated eta products is a statement
about their q-expansions, including when the first product equals 1. -/
theorem qExpansionEtaProductStep {ι : Type*} [Fintype ι]
    (δ p d : ι → ℕ) (r s : ι → ℤ) (hδ : ∀ i, 0 < δ i)
    (hs : ∀ i, s i = r i + (p i : ℤ) - (d i : ℤ))
    (hfreq : (∑ i, (δ i : ℤ) * s i) = (∑ i, (δ i : ℤ) * r i) + 24)
    {f g : ℍ → ℂ}
    (hf : f = dilatedEtaProduct (fun i => (δ i : ℤ)) r)
    (hg : g = dilatedEtaProduct (fun i => (δ i : ℤ)) s)
    (hfa : AnalyticAt ℂ (cuspFunction 1 f) 0) (hga : AnalyticAt ℂ (cuspFunction 1 g) 0)
    (hfp : Periodic (f ∘ ofComplex) 1) (hgp : Periodic (g ∘ ofComplex) 1)
    (hg₀ : cuspFunction 1 g 0 = 0) :
    qExpansion 1 g * (∏ i, etaEulerTaylor (δ i) ^ d i) =
      PowerSeries.X * (qExpansion 1 f * (∏ i, etaEulerTaylor (δ i) ^ p i)) := by
  let D := etaPositiveUnitProduct δ d
  let U := etaPositiveUnitProduct δ p
  have hD : AnalyticAt ℂ D 0 ∧ taylorSeriesAtZero D = ∏ i, etaEulerTaylor (δ i) ^ d i :=
    etaPositiveUnitProductAnalyticAndTaylor Finset.univ δ d hδ
  have hU : AnalyticAt ℂ U 0 ∧ taylorSeriesAtZero U = ∏ i, etaEulerTaylor (δ i) ^ p i :=
    etaPositiveUnitProductAnalyticAndTaylor Finset.univ δ p hδ
  have he : cuspFunction 1 g * D =ᶠ[𝓝 0] id * (cuspFunction 1 f * U) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    by_cases hz : q = 0
    · simp [hz, hg₀]
    · have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
      let z : ℍ := ⟨Periodic.invQParam 1 q, Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq' hz⟩
      have hzq : Periodic.qParam 1 (z : ℂ) = q := Periodic.qParam_right_inv one_ne_zero hz
      rw [← hzq]
      simp only [Pi.mul_apply, id_eq, eq_cuspFunction z one_ne_zero hfp, eq_cuspFunction z one_ne_zero hgp]
      rw [hf, hg]
      exact dilatedEtaProductStepAtQ δ p d r s hδ hs hfreq z
  have hId : taylorSeriesAtZero (id : ℂ → ℂ) = PowerSeries.X := by
    ext i
    simp +contextual [taylorSeriesAtZero, iteratedDeriv_id, PowerSeries.coeff_X]
  have hTaylor := taylorSeriesAtZeroCongr he
  rw [taylorSeriesAtZeroMul hga hD.1, taylorSeriesAtZeroMul analyticAt_id (hfa.mul hU.1),
    taylorSeriesAtZeroMul hfa hU.1, hD.2, hU.2, hId] at hTaylor
  exact hTaylor

#print axioms etaFactorSeriesConstant
#print axioms qExpansionEtaProductStep

end

end K124
