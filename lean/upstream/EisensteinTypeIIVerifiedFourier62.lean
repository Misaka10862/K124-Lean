import EisensteinTypeIIProbe62
import LevelThreeEtaVerifiedSpan

namespace K124

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp

theorem eisenstein125FourierSpanClosed : Eisenstein125FourierSpan :=
  eisenstein125FourierSpanVerified

/-- The weight-125 Fourier-span input is supplied by the checked eta basis
and finite change of basis. The Type II conductor comparison remains an input. -/
theorem eisensteinTypeIISpectrumAtTwoOfLevelBound62
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hne : 2 ≠ ℓ)
    (ι : Qbar ℓ ≃+* ℂ) (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (hAdm : UpperTheory.V.Z.Win.Dn.Adm2A ι 62 6 ρ)
    (A : ValuationSubring Ω) (hA : A.valuation (2 : Ω) < 1)
    (σ : G K Ω) (hσ : IsFrob A (2 ^ 2) σ)
    (hLevel : EisensteinTypeIILevelBound62 Ω ι) :
    EisensteinSpectralTraceAtTwo (Qbar ℓ) (ρ σ).val.trace :=
  eisensteinTypeIISpectrumAtTwo62 hne ι ρ hAdm A hA σ hσ hLevel eisenstein125FourierSpanClosed

theorem eisensteinTypeIISpectrumAtFiveOfLevelBound62
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hne : 5 ≠ ℓ)
    (ι : Qbar ℓ ≃+* ℂ) (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (hAdm : UpperTheory.V.Z.Win.Dn.Adm2A ι 62 6 ρ)
    (A : ValuationSubring Ω) (hA : A.valuation (5 : Ω) < 1)
    (σ : G K Ω) (hσ : IsFrob A (5 ^ 2) σ)
    (hLevel : EisensteinTypeIILevelBound62 Ω ι) :
    EisensteinSpectralTraceAtFive (Qbar ℓ) (ρ σ).val.trace :=
  eisensteinTypeIISpectrumAtFive62 hne ι ρ hAdm A hA σ hσ hLevel eisenstein125FourierSpanClosed

#print axioms eisenstein125FourierSpanClosed
#print axioms eisensteinTypeIISpectrumAtTwoOfLevelBound62
#print axioms eisensteinTypeIISpectrumAtFiveOfLevelBound62

end K124
