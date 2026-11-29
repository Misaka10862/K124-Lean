import StrictSelmerAtProbe
import FrobeniusProbeTrace

set_option maxHeartbeats 4000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
  UpperTheory.V.Z.J UpperTheory.V.SmallClassNumbers

/-- The actual Gaussian probe gives a near-trace admissible witness for any
nontrivial continuous strict Selmer class in weight 62. -/
theorem gaussianStrictProbe62
    (pointwise : OneCharU_s)
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hlarge : 2 ^ 31 < ℓ)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ)
    (w : HeightOneSpectrum (𝓞 GaussianField))
    [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
    (A : ValuationSubring Ω) (σ : G GaussianField Ω)
    (hl : (ℓ : 𝓞 GaussianField) ∉ w.asIdeal) (hA : IsPlaceOver A w)
    (hσ : IsFrob A (normV w) σ) (hnonzero : ¬ Vanish Ω ℓ c 62) :
    ∃ ρ : G GaussianField Ω →* GL (Fin 3) (Qbar ℓ),
      (Adm3U_s ι 62 2 ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι 62 8 ρ) ∧
      ‖(ρ σ).val.trace - (1 + (3 : Qbar ℓ) ^ 124 + ((3 : Qbar ℓ) ^ 124)⁻¹)‖ < 1 := by
  obtain ⟨ρ, hadm, htrace⟩ := smallTraceWitnessOfStrictSelmerClass pointwise Ω GaussianField c hc 62
    (gaussianGD62 Ω ℓ hlarge) ι σ hnonzero
  refine ⟨ρ, ?_, ?_⟩
  · simpa [gaussianDiscriminant] using hadm
  · rw [gaussianTargetTrace62 Ω c w A σ hl hA hσ] at htrace
    exact htrace

#print axioms gaussianStrictProbe62

end K124
