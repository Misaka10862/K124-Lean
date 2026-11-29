import EtaCuspProduct
import LevelThreeEtaExpansion
import Mathlib.Analysis.Analytic.Inverse

namespace K124

open Function UpperHalfPlane ModularForm Filter
open scoped BigOperators MatrixGroups ModularForm Topology

noncomputable section

set_option maxHeartbeats 1500000

private theorem qTwentyFourPower (z : ℂ) :
    Periodic.qParam 24 z ^ (24 : ℕ) = Periodic.qParam 1 z := by
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

def affineEtaConstant {α : SL(2, ℤ)} {δ : ℤ} (a : EtaCuspFactor α δ) : ℂ :=
  Periodic.qParam 24 ((a.x : ℂ) / (a.h : ℂ))

def affineEtaEulerBody {α : SL(2, ℤ)} {δ : ℤ}
    (a : EtaCuspFactor α δ) (m : ℕ) (q : ℂ) : ℂ :=
  etaEulerBody (Periodic.qParam 1 ((a.x : ℂ) / (a.h : ℂ)) * q ^ (24 * m))

private theorem qTwentyFourOfAffine {α : SL(2, ℤ)} {δ : ℤ} (a : EtaCuspFactor α δ)
    {w : ℕ} (hw : 0 < w) (m : ℕ) (hm : (m : ℤ) * a.h = (w : ℤ) * a.g) (z : ℍ) :
    Periodic.qParam 24 (a.affine z : ℂ) =
      affineEtaConstant a * Periodic.qParam (24 * (w : ℝ)) (z : ℂ) ^ m := by
  have hW : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hH : (a.h : ℂ) ≠ 0 := by exact_mod_cast a.h_pos.ne'
  have hmc : (m : ℂ) * (a.h : ℂ) = (w : ℂ) * (a.g : ℂ) := by exact_mod_cast hm
  have hSlope : (a.g : ℂ) / (a.h : ℂ) = (m : ℂ) / (w : ℂ) := by
    apply (div_eq_div_iff hH hW).2
    rw [mul_comm (a.g : ℂ), hmc]
  have he : (a.affine z : ℂ) = (a.x : ℂ) / (a.h : ℂ) + (m : ℂ) / (w : ℂ) * (z : ℂ) := by
    rw [EtaCuspFactor.affine, coe_etaCuspAffine, ← hSlope]
    ring
  simp only [he, affineEtaConstant, Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hW] <;> ring

/-- The eta expansion at one affine argument, with the leading power
and the unit Euler product written in period `24 w`. -/
theorem etaOfAffineAtQ {α : SL(2, ℤ)} {δ : ℤ} (a : EtaCuspFactor α δ)
    {w : ℕ} (hw : 0 < w) (m : ℕ) (hm : (m : ℤ) * a.h = (w : ℤ) * a.g) (z : ℍ) :
    let q := Periodic.qParam (24 * (w : ℝ)) (z : ℂ)
    eta (a.affine z : ℂ) = affineEtaConstant a * q ^ m * affineEtaEulerBody a m q := by
  dsimp only
  have he : eta (a.affine z : ℂ) = Periodic.qParam 24 (a.affine z : ℂ) *
      etaEulerBody (Periodic.qParam 1 (a.affine z : ℂ)) := rfl
  rw [he, ← qTwentyFourPower (a.affine z : ℂ), qTwentyFourOfAffine a hw m hm z,
    mul_pow, ← pow_mul, mul_comm m 24]
  simp only [affineEtaEulerBody, affineEtaConstant, qTwentyFourPower]

def affineEtaUnitProduct {ι : Type*} [Fintype ι] {α : SL(2, ℤ)} {δ : ι → ℤ}
    (a : ∀ i, EtaCuspFactor α (δ i)) (m : ι → ℕ) (r : ι → ℤ) (q : ℂ) : ℂ :=
  ∏ i, affineEtaEulerBody (a i) (m i) q ^ r i

private theorem analyticAtIntegerPowerOfUnit {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h₀ : f 0 ≠ 0) (r : ℤ) : AnalyticAt ℂ (fun q => f q ^ r) 0 := by
  cases r with
  | ofNat n =>
    change AnalyticAt ℂ (fun q => f q ^ (n : ℤ)) 0
    have hFun : (fun q : ℂ => f q ^ (n : ℤ)) = f ^ n := by
      funext q
      simp only [zpow_natCast, Pi.pow_apply]
    rw [hFun]
    exact hf.pow n
  | negSucc n =>
    change AnalyticAt ℂ (fun q => (f q ^ (n + 1 : ℕ))⁻¹) 0
    let g : ℂ → ℂ := f ^ (n + 1)
    have hg : AnalyticAt ℂ g 0 := hf.pow (n + 1)
    have hg₀ : g 0 ≠ 0 := pow_ne_zero (n + 1) h₀
    have hFun : ((fun _ : ℂ => (1 : ℂ)) / g) =
        (fun q => (f q ^ (n + 1 : ℕ))⁻¹) := by
      funext q
      simp only [g, Pi.div_apply, Pi.pow_apply, one_div]
    rw [← hFun]
    exact analyticAt_const.div hg hg₀

private theorem affineEtaEulerBodyZero {α : SL(2, ℤ)} {δ : ℤ} (a : EtaCuspFactor α δ)
    {m : ℕ} (hm : 0 < m) : affineEtaEulerBody a m 0 = 1 := by
  have hn : 24 * m ≠ 0 := Nat.mul_ne_zero (by decide) hm.ne'
  simp only [affineEtaEulerBody, zero_pow hn, mul_zero, etaEulerBody_zero]

theorem affineEtaUnitProductZero {ι : Type*} [Fintype ι] {α : SL(2, ℤ)} {δ : ι → ℤ}
    (a : ∀ i, EtaCuspFactor α (δ i)) (m : ι → ℕ) (r : ι → ℤ) (hm : ∀ i, 0 < m i) :
    affineEtaUnitProduct a m r 0 = 1 := by
  simp [affineEtaUnitProduct, affineEtaEulerBodyZero, hm]

theorem affineEtaUnitProductAnalytic {ι : Type*} [Fintype ι] {α : SL(2, ℤ)} {δ : ι → ℤ}
    (a : ∀ i, EtaCuspFactor α (δ i)) (m : ι → ℕ) (r : ι → ℤ) (hm : ∀ i, 0 < m i) :
    AnalyticAt ℂ (affineEtaUnitProduct a m r) 0 := by
  have h (i : ι) : AnalyticAt ℂ (fun q => affineEtaEulerBody (a i) (m i) q ^ r i) 0 := by
    have he : AnalyticAt ℂ (affineEtaEulerBody (a i) (m i)) 0 := by
      apply etaEulerBodyAnalytic.comp_of_eq
      · exact analyticAt_const.mul (analyticAt_id.pow (24 * m i))
      · have hn : 24 * m i ≠ 0 := Nat.mul_ne_zero (by decide) (hm i).ne'
        simp [zero_pow hn]
    exact analyticAtIntegerPowerOfUnit he (by rw [affineEtaEulerBodyZero _ (hm i)]; exact one_ne_zero) (r i)
  classical
  change AnalyticAt ℂ (fun q => ∏ i ∈ Finset.univ, affineEtaEulerBody (a i) (m i) q ^ r i) 0
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0)
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i).mul ih

/-- The analytic expansion of an actual eta product at an arbitrary
factored cusp. Its order in the period-`24 w` variable is `∑ mᵢ rᵢ`. -/
theorem etaProductCuspQProfile {ι : Type*} [Fintype ι]
    (α : SL(2, ℤ)) (δ r : ι → ℤ) (hδ : ∀ i, 0 < δ i)
    (a : ∀ i, EtaCuspFactor α (δ i)) (k : ℤ) (hweight : ∑ i, r i = 2 * k)
    {w : ℕ} (hw : 0 < w) (m : ι → ℕ) (hm : ∀ i, (m i : ℤ) * (a i).h = (w : ℤ) * (a i).g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℍ,
      let q := Periodic.qParam (24 * (w : ℝ)) (z : ℂ)
      (dilatedEtaProduct δ r ∣[k] α) z = c * q ^ (∑ i, (m i : ℤ) * r i) * affineEtaUnitProduct a m r q := by
  obtain ⟨c, hc, he⟩ := etaProductTranslatedToCusp α δ r hδ a k hweight
  refine ⟨c * (∏ i, affineEtaConstant (a i) ^ r i), mul_ne_zero hc ?_, fun z => ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Periodic.qParam_ne_zero _)
  · let q := Periodic.qParam (24 * (w : ℝ)) (z : ℂ)
    have hq : q ≠ 0 := Periodic.qParam_ne_zero _
    have hTerm (i : ι) : eta ((a i).affine z : ℂ) ^ r i =
        (affineEtaConstant (a i) ^ r i * q ^ ((m i : ℤ) * r i)) * affineEtaEulerBody (a i) (m i) q ^ r i := by
      rw [etaOfAffineAtQ (a i) hw (m i) (hm i) z]
      change (affineEtaConstant (a i) * q ^ m i * affineEtaEulerBody (a i) (m i) q) ^ r i = _
      rw [mul_zpow, mul_zpow, zpow_mul q, zpow_natCast]
    have hProduct : affineEtaProduct a r z =
        ((∏ i, affineEtaConstant (a i) ^ r i) * q ^ (∑ i, (m i : ℤ) * r i)) *
          affineEtaUnitProduct a m r q := by
      simp only [affineEtaProduct, affineEtaUnitProduct]
      simp_rw [hTerm]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, zpowProductOfSum _ hq]
    change (dilatedEtaProduct δ r ∣[k] α) z =
      c * (∏ i, affineEtaConstant (a i) ^ r i) * q ^ (∑ i, (m i : ℤ) * r i) *
        affineEtaUnitProduct a m r q
    rw [he z, hProduct]
    simp only [mul_assoc]

/-- A positive certified eta order implies vanishing at the translated cusp. -/
theorem etaProductTranslatedZeroAtCusp {ι : Type*} [Fintype ι]
    (α : SL(2, ℤ)) (δ r : ι → ℤ) (hδ : ∀ i, 0 < δ i)
    (a : ∀ i, EtaCuspFactor α (δ i)) (k : ℤ) (hweight : ∑ i, r i = 2 * k)
    {w : ℕ} (hw : 0 < w) (m : ι → ℕ) (hm₀ : ∀ i, 0 < m i)
    (hm : ∀ i, (m i : ℤ) * (a i).h = (w : ℤ) * (a i).g)
    (ht : 0 < ∑ i, (m i : ℤ) * r i) : IsZeroAtImInfty (dilatedEtaProduct δ r ∣[k] α) := by
  obtain ⟨c, _, hq⟩ := etaProductCuspQProfile α δ r hδ a k hweight hw m hm
  let n := (∑ i, (m i : ℤ) * r i).toNat
  have hn : (n : ℤ) = ∑ i, (m i : ℤ) * r i := Int.toNat_of_nonneg ht.le
  have hn₀ : n ≠ 0 := by omega
  let F (q : ℂ) := c * q ^ n * affineEtaUnitProduct a m r q
  have hF : AnalyticAt ℂ F 0 :=
    (analyticAt_const.mul (analyticAt_id.pow n)).mul (affineEtaUnitProductAnalytic a m r hm₀)
  have hZ : F 0 = 0 := by simp [F, hn₀]
  have hEq : (dilatedEtaProduct δ r ∣[k] α) = fun z : ℍ => F (Periodic.qParam (24 * (w : ℝ)) (z : ℂ)) := by
    funext z
    simpa only [F, zpow_natCast, ← hn] using hq z
  rw [hEq]
  have hw' : (0 : ℝ) < 24 * (w : ℝ) := mul_pos (by norm_num) (by exact_mod_cast hw)
  let q : ℍ → ℂ := fun z => Periodic.qParam (24 * (w : ℝ)) (z : ℂ)
  change Tendsto (F ∘ q) atImInfty (𝓝 0)
  have hLim : Tendsto (F ∘ q) atImInfty (𝓝 (F 0)) :=
    hF.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hw')
  rw [hZ] at hLim
  exact hLim

#print axioms etaOfAffineAtQ
#print axioms etaProductCuspQProfile
#print axioms etaProductTranslatedZeroAtCusp

end

end K124
