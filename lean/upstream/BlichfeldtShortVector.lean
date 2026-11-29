import BlichfeldtLatticeIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace K124

open MeasureTheory Set Metric
open scoped ENNReal Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

private theorem blichfeldtWeightMassLower (k : ℕ) (hDim : Module.finrank ℝ E = 2 * k) :
    ENNReal.ofReal ((Real.pi ^ k / (Nat.factorial k : ℝ)) / ((k : ℝ) + 1)) ≤
      ∫⁻ x : E, ENNReal.ofReal (max (1 - ‖x‖ ^ (2 : ℕ)) 0) ∂volume := by
  let f (x : E) := max (1 - ‖x‖ ^ (2 : ℕ)) 0
  let V : ℝ := Real.pi ^ k / (Nat.factorial k : ℝ)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hf : Continuous f := ((continuous_const.sub (continuous_norm.pow 2)).max continuous_const)
  have hfNonneg : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall fun x => by
    dsimp [f]
    exact le_max_right _ _
  change ENNReal.ofReal (V / ((k : ℝ) + 1)) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂volume
  rw [lintegral_eq_lintegral_meas_lt (f := f) volume hfNonneg hf.measurable.aemeasurable]
  have hPoly : Continuous (fun t : ℝ => (1 - t) ^ k * V) :=
    ((continuous_const.sub continuous_id).pow k).mul continuous_const
  have hInt : IntegrableOn (fun t : ℝ => (1 - t) ^ k * V) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hPoly.intervalIntegrable 0 1)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun t => (1 - t) ^ k * V := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k) hV
  have hIntegral : (∫ t : ℝ in (0 : ℝ)..1, (1 - t) ^ k * V) = V / ((k : ℝ) + 1) := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ k) 1]
    simp [integral_pow, div_eq_mul_inv, mul_comm]
  have hBall (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      {x : E | t < f x} = ball 0 (Real.sqrt (1 - t)) := by
    ext x
    change t < max (1 - ‖x‖ ^ (2 : ℕ)) 0 ↔ dist x 0 < Real.sqrt (1 - t)
    rw [dist_zero_right, Real.lt_sqrt (norm_nonneg x), lt_max_iff, or_iff_left (not_lt_of_ge ht.1.le)]
    constructor <;> intro h <;> linarith
  have hTail (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ENNReal.ofReal ((1 - t) ^ k * V) = volume {x : E | t < f x} := by
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [hBall t ht, InnerProductSpace.volume_ball_of_dim_even hDim, hDim, pow_mul]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ht',
      ← ENNReal.ofReal_pow ht', ← ENNReal.ofReal_mul (pow_nonneg ht' _)]
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ k * V) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt hn, ← intervalIntegral.integral_of_le zero_le_one,
        hIntegral]
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, volume {x : E | t < f x} :=
      setLIntegral_congr_fun measurableSet_Ioc hTail
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), volume {x : E | t < f x} := lintegral_mono_set Ioc_subset_Ioi_self

/-- A full lattice of covolume at most one in dimensions two, four or
six has a nonzero vector of squared length less than two. -/
theorem blichfeldtShortVector (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3)
    (hDim : Module.finrank ℝ E = 2 * k) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hCovol : addCovolume L E volume ≤ 1) :
    ∃ z : L, z ≠ 0 ∧ ‖(z : E)‖ ^ (2 : ℕ) < 2 := by
  by_contra h
  have hmin (z : L) (hz : z ≠ 0) : 2 ≤ ‖(z : E)‖ ^ (2 : ℕ) :=
    le_of_not_gt fun hLt => h ⟨z, hz, hLt⟩
  have hLower : (1 : ℝ) < (3 : ℝ) ^ k / (Nat.factorial k : ℝ) / ((k : ℝ) + 1) := by
    interval_cases k <;> norm_num [Nat.factorial]
  have hPi : (3 : ℝ) ^ k / (Nat.factorial k : ℝ) / ((k : ℝ) + 1) ≤
      Real.pi ^ k / (Nat.factorial k : ℝ) / ((k : ℝ) + 1) := by
    gcongr
    exact Real.pi_gt_three.le
  have hStrict := hLower.trans_le hPi
  have hMass := (blichfeldtWeightMassLower k hDim).trans
    ((blichfeldtLatticeIntegralLeCovolume L volume hmin).trans hCovol)
  have hReal := ENNReal.toReal_mono ENNReal.one_ne_top hMass
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hStrict.le), ENNReal.toReal_one] at hReal
  exact (not_lt_of_ge hReal) hStrict

#print axioms blichfeldtShortVector

/-- Integral squared lengths turn the strict short-vector bound into
the existence of a lattice vector of squared length one. -/
theorem blichfeldtUnitVector (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3)
    (hDim : Module.finrank ℝ E = 2 * k) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hCovol : addCovolume L E volume ≤ 1)
    (hIntegral : ∀ z : L, ∃ n : ℕ, ‖(z : E)‖ ^ (2 : ℕ) = n) :
    ∃ z : L, z ≠ 0 ∧ ‖(z : E)‖ ^ (2 : ℕ) = 1 := by
  obtain ⟨z, hz, hShort⟩ := blichfeldtShortVector k hk hk' hDim L hCovol
  obtain ⟨n, hn⟩ := hIntegral z
  have hzValue : (z : E) ≠ 0 := fun h => hz (Subtype.ext h)
  have hnPos : 0 < n := by
    have h : 0 < (n : ℝ) := hn ▸ pow_pos (norm_pos_iff.mpr hzValue) _
    exact_mod_cast h
  have hnLt : n < 2 := by
    have h : (n : ℝ) < 2 := hn ▸ hShort
    exact_mod_cast h
  have he : n = 1 := by omega
  exact ⟨z, hz, by simpa [he] using hn⟩

#print axioms blichfeldtUnitVector

end K124
