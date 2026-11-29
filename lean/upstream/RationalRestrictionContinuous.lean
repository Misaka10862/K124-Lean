import ReciprocityTheory.GaloisValuations.Global

namespace K124

open Formalism.ConjugateSelfDual ReciprocityTheory.Gal

/-- Restriction of scalars from an intermediate field to the ambient base
is continuous for the Krull topology. -/
theorem continuousRestrictionOfScalars {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (C : IntermediateField F Ω) [Algebra.IsIntegral C Ω] :
    Continuous (AlgEquiv.restrictScalarsHom F : (Ω ≃ₐ[C] Ω) →* (Ω ≃ₐ[F] Ω)) := by
  let r : (Ω ≃ₐ[C] Ω) →* (Ω ≃ₐ[F] Ω) := AlgEquiv.restrictScalarsHom F
  apply continuous_of_continuousAt_one r
  apply continuousAt_def.mpr
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, hE, hU⟩ := hU
  let b := Module.finBasis F E
  let V : Set (Ω ≃ₐ[C] Ω) := ⋂ i, {σ | σ ((b i : E) : Ω) = ((b i : E) : Ω)}
  have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
    isOpen_setOf_apply ((b i : E) : Ω) (· = (b i : E))
  refine Filter.mem_of_superset (hV.mem_nhds (by simp [V])) ?_
  intro σ hσ
  apply hU
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hb : (((r σ).toAlgHom.comp E.val).toLinearMap : E →ₗ[F] Ω) = E.val.toLinearMap :=
    b.ext fun i => Set.mem_iInter.mp hσ i
  exact congrArg (fun f : E →ₗ[F] Ω => f ⟨x, hx⟩) hb

#print axioms continuousRestrictionOfScalars

end K124
