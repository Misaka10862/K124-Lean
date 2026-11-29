import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

namespace K124

open MeasureTheory

/-- If a complex-linear map carries a reference real basis to the
integer basis of a full lattice, the ratio of their fundamental-domain
volumes is the squared absolute value of its complex determinant. -/
theorem complexLatticeCovolume {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [DecidableEq ι] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (A : E →ₗ[ℂ] E) (b : Module.Basis ι ℤ L) (b₀ : Module.Basis ι ℝ E)
    (h : ∀ i, (b i : E) = A (b₀ i)) :
    ZLattice.covolume L μ = Complex.normSq (LinearMap.det A) * μ.real (ZSpan.fundamentalDomain b₀) := by
  have hb : (((↑) : L → E) ∘ b) = A.restrictScalars ℝ ∘ b₀ := funext h
  rw [ZLattice.covolume_eq_det_mul_measureReal L μ b b₀, hb, Module.Basis.det_comp,
    Module.Basis.det_self, mul_one, LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
    abs_of_nonneg (Complex.normSq_nonneg _)]

#print axioms complexLatticeCovolume

end K124
