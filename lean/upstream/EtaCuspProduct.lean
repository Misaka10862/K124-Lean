import EtaCuspPower
import ContinuousEqualPowers
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Topology.Algebra.GroupWithZero

namespace K124

open UpperHalfPlane ModularForm ModularGroup
open scoped BigOperators Matrix MatrixGroups ModularForm

noncomputable section

set_option maxHeartbeats 2000000

/-- Integral triangular factorization of a scaled cusp representative. -/
structure EtaCuspFactor (α : SL(2, ℤ)) (δ : ℤ) where
  beta : SL(2, ℤ)
  g : ℤ
  x : ℤ
  h : ℤ
  g_pos : 0 < g
  h_pos : 0 < h
  factorization : (!![δ, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * (α : Matrix (Fin 2) (Fin 2) ℤ) =
    (beta : Matrix (Fin 2) (Fin 2) ℤ) * !![g, x; 0, h]

def EtaCuspFactor.affine {α : SL(2, ℤ)} {δ : ℤ} (a : EtaCuspFactor α δ) : ℍ → ℍ :=
  etaCuspAffine a.g a.x a.h a.g_pos a.h_pos

private theorem affineContinuous (g x h : ℤ) (hg : 0 < g) (hh : 0 < h) :
    Continuous (etaCuspAffine g x h hg hh) := by
  exact ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).upperHalfPlaneMk _

private theorem etaContinuousOnHalfPlane : Continuous fun z : ℍ => eta (z : ℂ) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact (differentiableAt_eta_of_mem_upperHalfPlaneSet z.2).continuousAt.comp
    UpperHalfPlane.continuous_coe.continuousAt

private theorem coe_etaCuspAffineDilation {δ : ℤ} (hδ : 0 < δ) (z : ℍ) :
    (etaCuspAffine δ 0 1 hδ (by decide) z : ℂ) = (δ : ℂ) * (z : ℂ) := by
  simpa only [Int.cast_zero, Int.cast_one, add_zero, div_one] using
    coe_etaCuspAffine (x := 0) hδ (by decide : (0 : ℤ) < 1) z

private theorem etaDilationContinuous {δ : ℤ} (hδ : 0 < δ) :
    Continuous fun z : ℍ => eta ((δ : ℂ) * (z : ℂ)) := by
  have hEq : (fun z : ℍ => eta (etaCuspAffine δ 0 1 hδ (by decide) z : ℂ)) =
      fun z : ℍ => eta ((δ : ℂ) * (z : ℂ)) :=
    funext fun z => congrArg eta (coe_etaCuspAffineDilation hδ z)
  rw [← hEq]
  exact etaContinuousOnHalfPlane.comp (affineContinuous δ 0 1 hδ (by decide))

private theorem etaDilationNeZero {δ : ℤ} (hδ : 0 < δ) (z : ℍ) :
    eta ((δ : ℂ) * (z : ℂ)) ≠ 0 := by
  rw [← coe_etaCuspAffineDilation hδ z]
  exact eta_ne_zero (etaCuspAffine δ 0 1 hδ (by decide) z).2

def dilatedEtaProduct {ι : Type*} [Fintype ι] (δ r : ι → ℤ) (z : ℍ) : ℂ :=
  ∏ i, eta ((δ i : ℂ) * (z : ℂ)) ^ r i

def affineEtaProduct {ι : Type*} [Fintype ι] {α : SL(2, ℤ)} {δ : ι → ℤ}
    (a : ∀ i, EtaCuspFactor α (δ i)) (r : ι → ℤ) (z : ℍ) : ℂ :=
  ∏ i, eta ((a i).affine z : ℂ) ^ r i

private theorem dilatedEtaProductContinuous {ι : Type*} [Fintype ι]
    (δ r : ι → ℤ) (hδ : ∀ i, 0 < δ i) : Continuous (dilatedEtaProduct δ r) := by
  exact continuous_finsetProd Finset.univ fun i _ =>
    (etaDilationContinuous (hδ i)).zpow₀ (r i) fun z => Or.inl (etaDilationNeZero (hδ i) z)

private theorem affineEtaProductContinuous {ι : Type*} [Fintype ι]
    {α : SL(2, ℤ)} {δ : ι → ℤ} (a : ∀ i, EtaCuspFactor α (δ i)) (r : ι → ℤ) :
    Continuous (affineEtaProduct a r) := by
  refine continuous_finsetProd Finset.univ fun i _ => ?_
  exact (etaContinuousOnHalfPlane.comp
    (affineContinuous (a i).g (a i).x (a i).h (a i).g_pos (a i).h_pos)).zpow₀ (r i) fun z =>
    Or.inl (eta_ne_zero ((a i).affine z).2)

theorem zpowProductOfSum {ι : Type*} (a : ℂ) (ha : a ≠ 0) (s : Finset ι) (r : ι → ℤ) :
    (∏ i ∈ s, a ^ r i) = a ^ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ ha, ih]

private theorem commuteZpowAndPower (a : ℂ) (r : ℤ) (n : ℕ) :
    (a ^ r) ^ n = (a ^ n) ^ r := by
  calc
    _ = a ^ (r * (n : ℤ)) := by rw [zpow_mul, zpow_natCast]
    _ = a ^ ((n : ℤ) * r) := by rw [mul_comm]
    _ = _ := by rw [zpow_mul, zpow_natCast]

private theorem cancelMiddleProductFactors {M : Type*} [CommMonoid M]
    (a b c d : M) (h : b * d = 1) : a * (b * c) * d = c * a := by
  calc
    _ = (c * a) * (b * d) := by ac_rfl
    _ = _ := by rw [h, mul_one]

private theorem etaCuspWeightCancellation {ι : Type*} [Fintype ι]
    (u v c : ι → ℂ) (r : ι → ℤ) (j : ℂ) (hj : j ≠ 0) (k : ℤ)
    (hweight : ∑ i, r i = 2 * k)
    (h : ∀ i, u i ^ (24 : ℕ) = v i ^ (24 : ℕ) * (j ^ (12 : ℤ) * c i)) :
    ((∏ i, u i ^ r i) * j ^ (-k)) ^ (24 : ℕ) =
      (∏ i, c i ^ r i) * (∏ i, v i ^ r i) ^ (24 : ℕ) := by
  have hp (b : ι → ℂ) : (∏ i, b i ^ r i) ^ (24 : ℕ) = ∏ i, (b i ^ (24 : ℕ)) ^ r i := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => commuteZpowAndPower (b i) (r i) 24
  have ht : (∏ i, (u i ^ (24 : ℕ)) ^ r i) =
      ∏ i, (v i ^ (24 : ℕ)) ^ r i * ((j ^ (12 : ℤ)) ^ r i * c i ^ r i) := by
    exact Finset.prod_congr rfl fun i _ => by rw [h i, mul_zpow, mul_zpow]
  have hExpo : (∏ i, (j ^ (12 : ℤ)) ^ r i) = j ^ (12 * (∑ i, r i)) := by
    rw [zpowProductOfSum _ (zpow_ne_zero _ hj), zpow_mul]
  have hc : j ^ (12 * (∑ i, r i)) * (j ^ (-k)) ^ (24 : ℕ) = 1 := by
    have hpow : (j ^ (-k)) ^ (24 : ℕ) = j ^ ((-k) * 24) := by
      rw [zpow_mul] <;> rfl
    rw [hpow, ← zpow_add₀ hj, hweight, show 12 * (2 * k) + (-k) * 24 = 0 by ring, zpow_zero]
  rw [mul_pow, hp u, ht, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hExpo, ← hp v]
  exact cancelMiddleProductFactors _ _ _ _ hc

/-- The actual slash translate of an eta product is a nonzero constant
times the product of the affine eta terms at that cusp. This avoids
choosing a square root multiplier for each individual eta term. -/
theorem etaProductTranslatedToCusp {ι : Type*} [Fintype ι]
    (α : SL(2, ℤ)) (δ r : ι → ℤ) (hδ : ∀ i, 0 < δ i)
    (a : ∀ i, EtaCuspFactor α (δ i)) (k : ℤ) (hweight : ∑ i, r i = 2 * k) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℍ,
      (dilatedEtaProduct δ r ∣[k] α) z = c * affineEtaProduct a r z := by
  have hAction : Continuous fun z : ℍ => α • z := by
    simpa only [ModularGroup.sl_moeb] using continuous_const_smul (α : GL (Fin 2) ℝ)
  have hD : Continuous fun z : ℍ => denom α z := by
    simp only [ModularGroup.denom_apply]
    exact (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
  have hCont : Continuous (dilatedEtaProduct δ r ∣[k] α) := by
    simp only [SL_slash_def]
    exact ((dilatedEtaProductContinuous δ r hδ).comp hAction).mul
      (hD.zpow₀ (-k) fun z => Or.inl (denom_ne_zero α z))
  have hNotZero (z : ℍ) : (dilatedEtaProduct δ r ∣[k] α) z ≠ 0 := by
    rw [SL_slash_apply]
    refine mul_ne_zero ?_ (zpow_ne_zero _ (denom_ne_zero α z))
    exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (etaDilationNeZero (hδ i) (α • z))
  have hAffine (z : ℍ) : affineEtaProduct a r z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (eta_ne_zero ((a i).affine z).2)
  let c (i : ι) : ℂ := ((a i).h : ℂ) ^ (-(12 : ℤ))
  refine proportionalOfContinuousPowers UpperHalfPlane.I hCont (affineEtaProductContinuous a r)
    hNotZero hAffine (by decide : 0 < (24 : ℕ)) (b := ∏ i, c i ^ r i) ?_
  intro z
  rw [SL_slash_apply]
  exact etaCuspWeightCancellation (fun i => eta ((δ i : ℂ) * ((α • z : ℍ) : ℂ)))
    (fun i => eta ((a i).affine z : ℂ)) c
    r (denom α z) (denom_ne_zero α z) k hweight fun i =>
      etaPowTwentyFourOfCuspFactor α (a i).beta (a i).g_pos (a i).h_pos (a i).factorization z

#print axioms etaProductTranslatedToCusp

end

end K124
