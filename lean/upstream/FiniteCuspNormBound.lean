import FiniteCuspNorm
import ActualEtaFourierTable
import QExpansionPeriodOrder

namespace K124

open UpperHalfPlane Filter Function OnePoint ModularForm ModularGroup CongruenceSubgroup
  Matrix.SpecialLinearGroup UpperTheory.V.Af
open scoped BigOperators Topology MatrixGroups ModularForm Manifold

private theorem qParamMultiplePeriodPow {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) (z : ℂ) :
    Periodic.qParam ((m : ℝ) * h) z ^ m = Periodic.qParam h z := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  field_simp [hm', hh'] <;> ring

/-- Changing from any positive period to an integral multiple scales
the order of a convergent q-expansion by that multiple. -/
theorem qExpansionOrderOfMultiplePeriod {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {f : ℍ → ℂ} (hp : Periodic (f ∘ ofComplex) h)
    (hpm : Periodic (f ∘ ofComplex) (((m : ℝ) * h : ℝ) : ℂ))
    (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) :
    (qExpansion ((m : ℝ) * h) f).order = (m : ℕ∞) * (qExpansion h f).order := by
  have hmh : 0 < (m : ℝ) * h := mul_pos (by exact_mod_cast hm) hh
  have ha := analyticAt_cuspFunction_zero hh hp hhol hbdd
  have ham := analyticAt_cuspFunction_zero hmh hpm hhol hbdd
  have heq : cuspFunction ((m : ℝ) * h) f =ᶠ[𝓝 0]
      cuspFunction h f ∘ fun q : ℂ => q ^ m := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    by_cases hz : q = 0
    · simp [hz, zero_pow hm.ne', cuspFunction_apply_zero hh ha hp,
        cuspFunction_apply_zero hmh ham hpm]
    · have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
      let τ : ℍ := ⟨Periodic.invQParam ((m : ℝ) * h) q,
        Periodic.im_invQParam_pos_of_norm_lt_one hmh hq' hz⟩
      have hτ : Periodic.qParam ((m : ℝ) * h) (τ : ℂ) = q :=
        Periodic.qParam_right_inv hmh.ne' hz
      rw [← hτ, Function.comp_apply, qParamMultiplePeriodPow hh hm,
        eq_cuspFunction τ hmh.ne' hpm, eq_cuspFunction τ hh.ne' hp]
  have hpow0 : (0 : ℂ) ^ m = 0 := zero_pow hm.ne'
  have hpow : AnalyticAt ℂ (fun q : ℂ => q ^ m) 0 := analyticAt_id.pow m
  have hcomp : analyticOrderAt (cuspFunction h f ∘ fun q : ℂ => q ^ m) 0 =
      analyticOrderAt (cuspFunction h f) ((0 : ℂ) ^ m) *
        analyticOrderAt (fun q : ℂ => q ^ m - (0 : ℂ) ^ m) 0 :=
    (hpow0.symm ▸ ha).analyticOrderAt_comp hpow
  have hmonomial : analyticOrderAt (fun q : ℂ => q ^ m) 0 = m := by
    rw [show (fun q : ℂ => q ^ m) = ((· - (0 : ℂ)) ^ m : ℂ → ℂ) by ext q; simp]
    exact analyticOrderAt_centeredMonomial
  rw [qExpansionOrderEqAnalyticOrder ham, qExpansionOrderEqAnalyticOrder ha, analyticOrderAt_congr heq]
  simpa only [hpow0, sub_zero, hmonomial, mul_comm] using hcomp

private theorem translationDenom (n : ℤ) (τ : ℍ) : denom (T ^ n : SL(2, ℤ)) τ = 1 := by
  rw [ModularGroup.denom_apply]
  change (((T ^ n : SL(2, ℤ)).val 1 0 : ℤ) : ℂ) * (τ : ℂ) +
    (((T ^ n : SL(2, ℤ)).val 1 1 : ℤ) : ℂ) = 1
  rw [ModularGroup.coe_T_zpow]
  simp

private theorem periodicOfTranslationSlash {k : ℤ} {f : ℍ → ℂ} (v : ℕ)
    (hf : f ∣[k] (T ^ (v : ℤ)) = f) : Periodic (f ∘ ofComplex) ((v : ℝ) : ℂ) := by
  intro z
  by_cases! hz : 0 < z.im
  · have hz' : 0 < (z + ((v : ℝ) : ℂ)).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz', ofComplex_apply_of_im_pos hz]
    let τ : ℍ := ⟨z, hz⟩
    have ht : (T ^ (v : ℤ)) • τ = ⟨z + ((v : ℝ) : ℂ), hz'⟩ := by
      rw [modular_T_zpow_smul, UpperHalfPlane.ext_iff]
      simp [coe_vadd, τ, add_comm]
    have hd := translationDenom (v : ℤ) τ
    have he := congrFun hf τ
    rw [SL_slash_apply, hd, one_zpow, mul_one, ht] at he
    exact he
  · have hz' : (z + ((v : ℝ) : ℂ)).im ≤ 0 := by simpa using hz
    change f (ofComplex (z + ((v : ℝ) : ℂ))) = f (ofComplex z)
    rw [ofComplex_apply_of_im_nonpos hz', ofComplex_apply_of_im_nonpos hz]

private theorem periodOfCharacterTranslate {N k : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) (k : ℤ)} (hf : HasChar k χ f)
    (a : SL(2, ℤ)) (v : ℕ)
    (hΓ : a * T ^ (v : ℤ) * a⁻¹ ∈ Gamma0 N)
    (hχ : χ ((a * T ^ (v : ℤ) * a⁻¹) 1 1 : ZMod N) = 1) :
    Periodic ((principalLevelTranslate f a : ℍ → ℂ) ∘ ofComplex) ((v : ℝ) : ℂ) := by
  apply periodicOfTranslationSlash
  rw [principalLevelTranslate_coe, ← SlashAction.slash_mul,
    show a * T ^ (v : ℤ) = (a * T ^ (v : ℤ) * a⁻¹) * a by simp,
    SlashAction.slash_mul, hf _ hΓ, hχ, one_smul]

private theorem positiveOrderAtCusp {N : ℕ} [NeZero N] {k : ℤ}
    (hN : 0 < N) (F : CuspForm (Gamma N) k)
    {v : ℕ} (hv : 0 < v) :
    1 ≤ (qExpansion (v : ℝ) F).order := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  letI : Fact (IsCusp OnePoint.infty (Gamma N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨(Gamma N : Subgroup (GL (Fin 2) ℝ)).isCusp_of_mem_strictPeriods hN' (level_mem_principal_periods N)⟩
  have hzero : IsZeroAtImInfty (F : ℍ → ℂ) := CuspFormClass.zero_at_infty F
  refine PowerSeries.nat_le_order _ 1 fun i hi => ?_
  obtain rfl : i = 0 := by omega
  rw [qExpansion_coeff, iteratedDeriv_zero, hzero.cuspFunction_apply_zero hv', mul_zero]

/-- The cusp widths contribute to the norm bound, including doubled
widths at the cusps where the character is nontrivial. -/
theorem cuspEqZeroOfFiniteNormBound {N k m r : ℕ} [NeZero N]
    (hN : 0 < N) (R : Fin m → SL(2, ℤ)) (σS σT : Equiv.Perm (Fin m))
    (hS : ∀ i, R i * S * (R (σS i))⁻¹ ∈ Gamma0 N)
    (hT : ∀ i, R i * T * (R (σT i))⁻¹ ∈ Gamma0 N)
    (i₀ : Fin m) (hR : R i₀ = 1)
    (width scale : Fin m → ℕ) (hwidth : ∀ i, 0 < width i)
    (hscale : ∀ i, 0 < scale i) (hprod : ∀ i, scale i * width i = N)
    {χ : DirichletCharacter ℂ N} (f : CuspForm (Gamma1 N) (k : ℤ)) (hf : HasChar k χ f)
    (hχ : ∀ γ ∈ Gamma0 N, (χ (γ 1 1 : ZMod N)) ^ (2 : ℕ) = 1)
    (hCusp : ∀ i, let P := R i * T ^ (width i : ℤ) * (R i)⁻¹
      P ∈ Gamma0 N ∧ χ (P 1 1 : ZMod N) = 1)
    (hb : N * (2 * k * m / 12) < 2 * ∑ i, if i = i₀ then N * r else scale i)
    (hc : ∀ n < r, (qExpansion 1 f).coeff n = 0) :
    f = 0 := by
  by_contra hne
  obtain ⟨F, hF⟩ := existsLevelOneSquareNorm hN R σS σT hS hT f hf hχ
  let Q (i : Fin m) := qExpansion (N : ℝ) (principalLevelTranslate f (R i))
  let B (i : Fin m) := if i = i₀ then N * r else scale i
  have hQ (i : Fin m) : (B i : ℕ∞) ≤ (Q i).order := by
    by_cases hi : i = i₀
    · subst i
      have hpN : Periodic ((f : ℍ → ℂ) ∘ ofComplex) ((N : ℝ) : ℂ) := by
        simpa only [hR, principalLevelTranslate_coe, SlashAction.slash_one] using
          (SlashInvariantFormClass.periodic_comp_ofComplex (principalLevelTranslate f (R i₀))
            (level_mem_principal_periods N))
      rw [show Q i₀ = qExpansion (N : ℝ) f by simp [Q, hR],
        qExpansionOrderOfNatPeriod hN
          (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_Gamma1_periods N)) hpN f.holo'
          (ModularFormClass.bdd_at_infty f), show B i₀ = N * r by simp [B], ENat.natCast_mul]
      have he : (r : ℕ∞) ≤ (qExpansion 1 f).order := PowerSeries.nat_le_order _ _ hc
      gcongr
    · let G := principalLevelTranslate f (R i)
      have hp : Periodic ((G : ℍ → ℂ) ∘ ofComplex) ((width i : ℝ) : ℂ) :=
        periodOfCharacterTranslate hf (R i) (width i) (hCusp i).1 (hCusp i).2
      have hmul : (scale i : ℝ) * (width i : ℝ) = (N : ℝ) := by exact_mod_cast hprod i
      have hpN : Periodic ((G : ℍ → ℂ) ∘ ofComplex)
          (((scale i : ℝ) * (width i : ℝ) : ℝ) : ℂ) := by
        rw [hmul]
        exact SlashInvariantFormClass.periodic_comp_ofComplex G (level_mem_principal_periods N)
      have hv : 0 < (width i : ℝ) := by exact_mod_cast (hwidth i)
      have horder := qExpansionOrderOfMultiplePeriod hv (hscale i) hp hpN G.holo'
        (ModularFormClass.bdd_at_infty G)
      rw [hmul] at horder
      have hLow := positiveOrderAtCusp hN G (hwidth i)
      change (B i : ℕ∞) ≤ (qExpansion (N : ℝ) G).order
      rw [horder, show B i = scale i by simp [B, hi]]
      calc
        _ = (scale i : ℕ∞) * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr
  have hOrd : ((2 * ∑ i, B i : ℕ) : ℕ∞) ≤ (qExpansion (N : ℝ) F).order := by
    rw [hF, Finset.mul_sum, Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_))
      (PowerSeries.le_order_prod (fun i => Q i ^ (2 : ℕ)) Finset.univ)
    rw [pow_two, PowerSeries.order_mul, two_mul, ENat.natCast_add]
    exact add_le_add (hQ i) (hQ i)
  have hpN : (N : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z, AddSubgroup.mem_zmultiples_iff]
    exact ⟨(N : ℤ), by simp⟩
  have hBig : ((2 * k * m / 12 : ℕ) : ℕ∞) < (qExpansion 1 F).order := by
    by_contra! hSmall
    have hperiod := qExpansionOrderOfNatPeriod hN
      (SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL)
      (SlashInvariantFormClass.periodic_comp_ofComplex F hpN) F.holo'
      (ModularFormClass.bdd_at_infty F)
    have hUpper : (qExpansion (N : ℝ) F).order ≤ ((N * (2 * k * m / 12) : ℕ) : ℕ∞) := by
      rw [hperiod, ENat.natCast_mul]
      gcongr
    have hLower : ((N * (2 * k * m / 12) : ℕ) : ℕ∞) < ((2 * ∑ i, B i : ℕ) : ℕ∞) :=
      ENat.natCast_lt_natCast.mpr hb
    exact (not_lt_of_ge (hOrd.trans hUpper)) hLower
  have hWeight : (((k : ℤ) + k) * (m : ℤ)) = ((2 * k * m : ℕ) : ℤ) := by push_cast; ring
  have hFzero : F = 0 := by
    apply ModularForm.sturm_bound_levelOne
    have hBound : (((k : ℤ) + k) * (m : ℤ)).toNat = 2 * k * m := by
      rw [hWeight, Int.toNat_natCast]
    simpa only [hBound] using hBig
  have hFnonzero : qExpansion (N : ℝ) F ≠ 0 := by
    rw [hF]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (qExpansionOfPrincipalTranslateNeZero hN hne (R i))
  exact hFnonzero (by rw [hFzero]; exact qExpansion_zero _)

#print axioms qExpansionOrderOfMultiplePeriod
#print axioms cuspEqZeroOfFiniteNormBound

end K124
