import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.MeasureTheory.Measure.Prod

namespace K124

open MeasureTheory Set
open scoped ENNReal

/-- A product basis has the product fundamental domain, so its
fundamental-domain volume is the product of the two volumes. -/
theorem fundamentalDomainProductVolume {E F ι κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F]
    [SFinite (volume : Measure F)]
    (b : Module.Basis ι ℝ E) (c : Module.Basis κ ℝ F) :
    ((volume : Measure E).prod (volume : Measure F)) (ZSpan.fundamentalDomain (b.prod c)) =
      volume (ZSpan.fundamentalDomain b) * volume (ZSpan.fundamentalDomain c) := by
  have hDom : ZSpan.fundamentalDomain (b.prod c) =
      ZSpan.fundamentalDomain b ×ˢ ZSpan.fundamentalDomain c := by
    ext x
    simp only [Set.mem_prod, ZSpan.mem_fundamentalDomain]
    constructor
    · intro h
      exact ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩
    · rintro ⟨hb, hc⟩ (i | j)
      · exact hb i
      · exact hc j
  rw [hDom, Measure.prod_prod]

#print axioms fundamentalDomainProductVolume

end K124
