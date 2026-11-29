import EtaCuspProduct
import EtaParabolicTransformation
import GaussianCharacterOfParabolics

namespace K124

open UpperHalfPlane ModularForm ModularGroup
open scoped BigOperators MatrixGroups ModularForm

noncomputable section

theorem etaTranslationPhaseAdd (m n : ℤ) : etaTranslationPhase (m + n) =
    etaTranslationPhase m * etaTranslationPhase n := by
  simp only [etaTranslationPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phaseZpow (m r : ℤ) : etaTranslationPhase m ^ r = etaTranslationPhase (m * r) := by
  simp only [etaTranslationPhase, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private theorem phaseProduct {ι : Type*} (s : Finset ι) (n : ι → ℤ) :
    (∏ i ∈ s, etaTranslationPhase (n i)) = etaTranslationPhase (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [etaTranslationPhase]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, etaTranslationPhaseAdd]

private theorem affineShift {α : SL(2, ℤ)} {δ : ℤ} (a : EtaCuspFactor α δ)
    (w m : ℤ) (hm : m * a.h = w * a.g) (z : ℍ) :
    (a.affine ((w : ℝ) +ᵥ z) : ℂ) = (a.affine z : ℂ) + (m : ℂ) := by
  have hc : (m : ℂ) * (a.h : ℂ) = (w : ℂ) * (a.g : ℂ) := by exact_mod_cast hm
  have hh : (a.h : ℂ) ≠ 0 := by exact_mod_cast a.h_pos.ne'
  simp only [EtaCuspFactor.affine, coe_etaCuspAffine, coe_vadd, Complex.ofReal_intCast]
  field_simp [hh]
  linear_combination -hc

/-- The multiplier of the parabolic at a cusp is the exact phase of the
weighted sum of its integer eta frequencies. -/
theorem etaProductParabolicMultiplier {ι : Type*} [Fintype ι]
    (α : SL(2, ℤ)) (δ r : ι → ℤ) (hδ : ∀ i, 0 < δ i)
    (a : ∀ i, EtaCuspFactor α (δ i)) (k : ℤ) (hweight : ∑ i, r i = 2 * k)
    (w : ℤ) (m : ι → ℤ) (hm : ∀ i, m i * (a i).h = w * (a i).g) :
    dilatedEtaProduct δ r ∣[k] (α * T ^ w * α⁻¹) =
      etaTranslationPhase (∑ i, m i * r i) • dilatedEtaProduct δ r := by
  obtain ⟨c, _, hCusp⟩ := etaProductTranslatedToCusp α δ r hδ a k hweight
  apply cuspStabilizerLawOfTranslateLaw
  funext z
  have hden : denom (T ^ w : SL(2, ℤ)) z = 1 := by
    rw [ModularGroup.denom_apply]
    change (((T ^ w : SL(2, ℤ)).val 1 0 : ℤ) : ℂ) * (z : ℂ) +
      (((T ^ w : SL(2, ℤ)).val 1 1 : ℤ) : ℂ) = 1
    rw [ModularGroup.coe_T_zpow]
    simp
  rw [SL_slash_apply, hden, one_zpow, mul_one, modular_T_zpow_smul,
    hCusp ((w : ℝ) +ᵥ z), Pi.smul_apply, hCusp z]
  have hprod : affineEtaProduct a r ((w : ℝ) +ᵥ z) =
      etaTranslationPhase (∑ i, m i * r i) * affineEtaProduct a r z := by
    have hShift (i : ι) := affineShift (a i) w (m i) (hm i) z
    simp only [affineEtaProduct]
    simp_rw [hShift, etaIntegralShift, mul_zpow, phaseZpow]
    rw [Finset.prod_mul_distrib, phaseProduct]
  rw [hprod, smul_eq_mul]
  ring

#print axioms etaProductParabolicMultiplier

end

end K124
