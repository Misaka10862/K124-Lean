import ActualCyclicQuotient5
import Development.AbelianVarietyTheory.Definitions.Divisors.LineOppositeParabolicUnitaryLeviSectionEq

/-! The Stage 4 cyclic-quotient fixed-vector argument as a small proof root.
The source is any actual smooth representation. This constructs the local
irreducible fixed subquotient and does not assert global occurrence. -/

noncomputable section
namespace K124.UnitaryNeighbors
open GlobalTheory.PRep GlobalTheory.LGrp GlobalTheory.SmGL

/-- The proved cyclic quotient retains the actual nonzero fixed vector.
Smoothness is inherited from the given representation, rather than
assumed for an ambient function space. -/
theorem actualIrreducibleFixedSubquotient
    {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (hπ : IsSmooth π)
    (K : Subgroup G) (x : V) (hx : x ≠ 0)
    (hxK : ∀ k ∈ K, π k x = x) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y)
      (τ : Representation ℂ G Y) (y : Y),
      IsIrrSmooth τ ∧ GlobalTheory.LGrp.IsSubquot τ π ∧
      y ≠ 0 ∧ ∀ k ∈ K, τ k y = y := by
  classical
  obtain ⟨Y, _, _, τ, y, hIrr, hSub, hy, hRel⟩ :=
    K124.QuotientGenerator5.exists_irreducible_subquotient G V π x hx
  refine ⟨Y, inferInstance, inferInstance, τ, y,
    ⟨hSub.isSmooth hπ, hIrr⟩, hSub, hy, ?_⟩
  intro k hk
  have h := hRel Unit {()} (fun _ => k) (fun _ => 1) 1 (by
    simpa only [Finset.sum_singleton, one_smul] using hxK k hk)
  simpa only [Finset.sum_singleton, one_smul] using h

#print axioms actualIrreducibleFixedSubquotient

end K124.UnitaryNeighbors
