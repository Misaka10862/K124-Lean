import BlichfeldtPackingWeight
import Mathlib.Algebra.Module.ZLattice.Covolume

namespace K124

open MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def packingWeight (x : E) : ℝ≥0∞ := ENNReal.ofReal (max (1 - ‖x‖ ^ (2 : ℕ)) 0)

private theorem packingWeightSumLeOne (L : Submodule ℤ E)
    (hmin : ∀ z : L, z ≠ 0 → 2 ≤ ‖(z : E)‖ ^ (2 : ℕ)) (x : E) :
    (∑' z : L, packingWeight ((z : E) + x)) ≤ 1 := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  unfold packingWeight
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => le_max_right _ _]
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (blichfeldtPackingWeightLeOne s (fun z : L => (z : E) + x) ?_)
  intro i _ j _ hij
  have he : (i : E) + x - ((j : E) + x) = ((i - j : L) : E) := by
    rw [Submodule.coe_sub]
    abel
  rw [he]
  exact hmin _ (sub_ne_zero.mpr hij)

/-- Integrating the translated Blichfeldt weight over a fundamental
domain bounds its integral on the whole space by the lattice covolume. -/
theorem blichfeldtLatticeIntegralLeCovolume [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (hmin : ∀ z : L, z ≠ 0 → 2 ≤ ‖(z : E)‖ ^ (2 : ℕ)) :
    (∫⁻ x, ENNReal.ofReal (max (1 - ‖x‖ ^ (2 : ℕ)) 0) ∂μ) ≤ addCovolume L E μ := by
  letI : MeasurableVAdd L E := inferInstanceAs (MeasurableVAdd L.toAddSubgroup E)
  letI : VAddInvariantMeasure L E μ := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E μ)
  let b := Module.Free.chooseBasis ℤ L
  let D := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hD : IsAddFundamentalDomain L D μ := ZLattice.isAddFundamentalDomain b μ
  have hm (z : L) : AEMeasurable (fun x => packingWeight ((z : E) + x)) (μ.restrict D) := by
    exact ((continuous_const.sub ((continuous_const.add continuous_id).norm.pow 2)).max
      continuous_const).measurable.ennreal_ofReal.aemeasurable
  change (∫⁻ x, packingWeight x ∂μ) ≤ addCovolume L E μ
  calc
    _ = ∑' z : L, ∫⁻ x in D, packingWeight ((z : E) + x) ∂μ := hD.lintegral_eq_tsum'' packingWeight
    _ = ∫⁻ x in D, ∑' z : L, packingWeight ((z : E) + x) ∂μ := (lintegral_tsum hm).symm
    _ ≤ ∫⁻ _ in D, (1 : ℝ≥0∞) ∂μ := lintegral_mono (packingWeightSumLeOne L hmin)
    _ = μ D := by simp
    _ = addCovolume L E μ := (hD.covolume_eq_volume μ).symm

#print axioms blichfeldtLatticeIntegralLeCovolume

end K124
