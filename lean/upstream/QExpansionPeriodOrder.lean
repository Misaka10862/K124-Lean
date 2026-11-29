import Mathlib.Analysis.Analytic.Order
import Mathlib.Geometry.Manifold.Notation
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

namespace K124

open UpperHalfPlane Filter Function
open scoped Topology Manifold

/-- The formal order of a convergent q-expansion is the analytic order of
its cusp function at zero. -/
theorem qExpansionOrderEqAnalyticOrder {h : ℝ} {f : ℍ → ℂ}
    (ha : AnalyticAt ℂ (cuspFunction h f) 0) :
    (qExpansion h f).order = analyticOrderAt (cuspFunction h f) 0 := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
  have hcoeff (i : ℕ) : (qExpansion h f).coeff i = 0 ↔
      iteratedDeriv i (cuspFunction h f) 0 = 0 := by
    rw [qExpansion_coeff, mul_eq_zero]
    simp [Nat.factorial_ne_zero]
  exact ⟨fun hn i hi => (hcoeff i).mp (PowerSeries.coeff_of_lt_order i
      ((ENat.natCast_lt_natCast.mpr hi).trans_le hn)),
    fun hn => PowerSeries.nat_le_order _ _ fun i hi => (hcoeff i).mpr (hn i hi)⟩

private lemma qParam_natWidth_pow {m : ℕ} (hm : 0 < m) (z : ℂ) :
    Periodic.qParam (m : ℝ) z ^ m = Periodic.qParam 1 z := by
  rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_nsmul]
  congr 1
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  push_cast
  rw [nsmul_eq_mul]
  field_simp

/-- Passing from period one to a positive integral period multiplies the
vanishing order by the period, including for the zero form. -/
theorem qExpansionOrderOfNatPeriod {m : ℕ} (hm : 0 < m) {f : ℍ → ℂ}
    (hperOne : Periodic (f ∘ ofComplex) 1)
    (hper : Periodic (f ∘ ofComplex) (m : ℝ))
    (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) :
    (qExpansion (m : ℝ) f).order = (m : ℕ∞) * (qExpansion 1 f).order := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have haOne := analyticAt_cuspFunction_zero zero_lt_one hperOne hhol hbdd
  have ha := analyticAt_cuspFunction_zero hm' hper hhol hbdd
  have heq : cuspFunction (m : ℝ) f =ᶠ[𝓝 0]
      cuspFunction 1 f ∘ fun q : ℂ => q ^ m := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    by_cases hz : q = 0
    · simp [hz, zero_pow hm.ne',
        cuspFunction_apply_zero hm' ha hper, cuspFunction_apply_zero zero_lt_one haOne hperOne]
    · have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
      let τ : ℍ := ⟨Periodic.invQParam (m : ℝ) q,
        Periodic.im_invQParam_pos_of_norm_lt_one hm' hq' hz⟩
      have hτ : Periodic.qParam (m : ℝ) (τ : ℂ) = q :=
        Periodic.qParam_right_inv hm'.ne' hz
      rw [← hτ, Function.comp_apply, qParam_natWidth_pow hm,
        eq_cuspFunction τ hm'.ne' hper, eq_cuspFunction τ one_ne_zero hperOne]
  have hpow0 : (0 : ℂ) ^ m = 0 := zero_pow hm.ne'
  have hp : AnalyticAt ℂ (fun q : ℂ => q ^ m) 0 := by fun_prop
  have hcomp : analyticOrderAt (cuspFunction 1 f ∘ fun q : ℂ => q ^ m) 0 =
      analyticOrderAt (cuspFunction 1 f) ((0 : ℂ) ^ m) *
        analyticOrderAt (fun q : ℂ => q ^ m - (0 : ℂ) ^ m) 0 :=
    (hpow0.symm ▸ haOne).analyticOrderAt_comp hp
  have hmonomial : analyticOrderAt (fun q : ℂ => q ^ m) 0 = m := by
    have hfun : ((· - (0 : ℂ)) ^ m : ℂ → ℂ) = fun q : ℂ => q ^ m := by
      funext q
      simp
    rw [← hfun]
    exact analyticOrderAt_centeredMonomial
  rw [qExpansionOrderEqAnalyticOrder ha, qExpansionOrderEqAnalyticOrder haOne, analyticOrderAt_congr heq]
  simpa only [hpow0, sub_zero, hmonomial, mul_comm] using hcomp

#print axioms qExpansionOrderEqAnalyticOrder
#print axioms qExpansionOrderOfNatPeriod

end K124
