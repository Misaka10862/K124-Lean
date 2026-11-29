import HilbertRestrictionLocal

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped Pointwise

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

section

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
  (C : IntermediateField ℚ Ω) [Normal ℚ C]

/-- Conjugation by a rational automorphism transports a cyclotomic
Frobenius to the Frobenius of the transported prime. -/
theorem frobeniusConjugationOverCyclotomicField
    (g : Ω ≃ₐ[ℚ] Ω) (σ σ' : Ω ≃ₐ[C] Ω)
    (hConj : σ'.restrictScalars ℚ = g * σ.restrictScalars ℚ * g⁻¹)
    (v : HeightOneSpectrum (𝓞 C)) (A : ValuationSubring Ω)
    (hv : IsPlaceOver A v) (hσ : IsFrob A (normV v) σ) :
    IsPlaceOver (g • A) ((g.restrictNormal C) • v) ∧
      IsFrob (g • A) (normV ((g.restrictNormal C) • v)) σ' := by
  let s := g.restrictNormal C
  have hInv : (g⁻¹ : Ω ≃ₐ[ℚ] Ω).restrictNormal C = s⁻¹ :=
    map_inv (AlgEquiv.restrictNormalHom C) g
  have hAction (x : 𝓞 C) :
      (g⁻¹ : Ω ≃ₐ[ℚ] Ω) (algebraMap C Ω (x : C)) =
        algebraMap C Ω ((s⁻¹ • x : 𝓞 C) : C) := by
    change _ = algebraMap C Ω ((s⁻¹ : C ≃ₐ[ℚ] C) (x : C))
    rw [← hInv, AlgEquiv.restrictNormal_commutes]
  have hNorm : normV (s • v) = normV v := by
    unfold normV
    exact Nat.card_congr (Ideal.quotientEquiv v.asIdeal (s • v).asIdeal
      (MulSemiringAction.toRingEquiv _ (𝓞 C) s)
      (by change s • v.asIdeal = _; rw [Ideal.pointwise_smul_def]; rfl)).toEquiv.symm
  constructor
  · intro x
    change (g • A).valuation (algebraMap C Ω (x : C)) < 1 ↔ x ∈ (s • v).asIdeal
    rw [smul_valuation_lt_one_iff, hAction, hv]
    change s⁻¹ • x ∈ v.asIdeal ↔ x ∈ s • v.asIdeal
    exact (Ideal.mem_pointwise_smul_iff_inv_smul_mem).symm
  · change IsFrob (g • A) (normV (s • v)) σ'
    rw [hNorm]
    constructor
    · change (σ'.restrictScalars ℚ) • (g • A) = g • A
      rw [hConj, mul_smul, mul_smul, inv_smul_smul]
      change g • (σ • A) = g • A
      rw [hσ.1]
    · intro x hx
      have hx' : A.valuation ((g⁻¹ : Ω ≃ₐ[ℚ] Ω) x) ≤ 1 := by
        apply (A.valuation_le_one_iff _).mpr
        change (g⁻¹ : Ω ≃ₐ[ℚ] Ω) • x ∈ A
        exact ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mp
          (((g • A).valuation_le_one_iff x).mp hx)
      have hEq : σ' x - x ^ normV v =
          g (σ ((g⁻¹ : Ω ≃ₐ[ℚ] Ω) x) - ((g⁻¹ : Ω ≃ₐ[ℚ] Ω) x) ^ normV v) := by
        have he := congrArg (fun t : Ω ≃ₐ[ℚ] Ω => t x) hConj
        simp only [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply] at he
        rw [he, map_sub, map_pow, mul_inv_apply]
      rw [hEq, smul_valuation_lt_one_iff, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
      exact hσ.2 _ hx'

end

#print axioms frobeniusConjugationOverCyclotomicField

end K124
