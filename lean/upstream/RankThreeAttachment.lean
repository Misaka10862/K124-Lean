import RankThreeProbeLocal
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.KeepLevel

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Keep

/-- The actual weight-62 admissible witness determines a conjugate-self-dual
cuspidal representation of the specified signature. -/
theorem rankThreeAttachment62
    (P : UpperTheory.V.Af.Hypotheses')
    {K Ω : Type} [Field K] [NumberField K] [IsCMField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (h : UpperTheory.V.Z.J.Adm3U_s ι 62 2 ρ) :
    ∃ π : CuspSub K 3, π ∈ SigK K ![(61 : ℤ), -1, -63] 2 ∧
      ∀ w : HeightOneSpectrum (𝓞 K), (ℓ : 𝓞 K) ∉ w.asIdeal →
        ∀ B, (CG.mk π).HasSat w B → FrobEig ι (tw ρ (cycBar K Ω ℓ)⁻¹) w
          (algSat 3 (normV w) B) := by
  have hLevel := admissibleRankThreeTwistedLevel62 ι ρ h
  have hWeights : StrictAnti (![(61 : ℤ), -1, -63] : Fin 3 → ℤ) := by
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i <;> decide
  have hOdd := oddTw' (cycBar K Ω ℓ)⁻¹ (oddA_of_unl h.unl)
  have hWit := h.toAdm3.aut.2 hLevel.cont
  obtain ⟨π, hReg, hDual, hAtt⟩ := h.toAdm3.aut.1
  exact ⟨π, levelKA_alt P K 3 (by decide) _ hWeights 2 (by decide) ℓ hℓ2
    Ω ι _ π hLevel hOdd hWit hReg hDual hAtt⟩

/-- At primes away from two and the coefficient characteristic, the signature
gives a spherical Satake parameter and the geometric Frobenius trace. -/
theorem rankThreeSatakeAwayFromTwo62
    (P : UpperTheory.V.Af.Hypotheses') (spherical : SatK)
    {K Ω : Type} [Field K] [NumberField K] [IsCMField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (h : UpperTheory.V.Z.J.Adm3U_s ι 62 2 ρ)
    (w : HeightOneSpectrum (𝓞 K)) (h2 : (2 : 𝓞 K) ∉ w.asIdeal)
    (hℓ : (ℓ : 𝓞 K) ∉ w.asIdeal)
    (A : ValuationSubring Ω) (hA : IsPlaceOver A w) (σ : G K Ω) (hσ : IsFrob A (normV w) σ) :
    ∃ (π : CuspSub K 3) (B : Multiset ℂˣ),
      π ∈ SigK K ![(61 : ℤ), -1, -63] 2 ∧ (CG.mk π).HasSat w B ∧
        ι (ρ σ⁻¹).val.trace = (B.map fun b => (b : ℂ)).sum := by
  obtain ⟨π, hSig, hComp⟩ := rankThreeAttachment62 P hℓ2 ι ρ h
  obtain ⟨B, hB⟩ := spherical K 3 2 π hSig.2.2 w h2
  exact ⟨π, B, hSig, hB, rankThreeGeometricTraceOfFrobEig ι ρ w hℓ A hA σ hσ B
    (hComp w hℓ B hB)⟩

#print axioms rankThreeAttachment62
#print axioms rankThreeSatakeAwayFromTwo62

end K124
