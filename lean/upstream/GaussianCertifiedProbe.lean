import GaussianSelmerComparison
import GaussianPairCertificate

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
  UpperTheory.V.Z.J UpperTheory.V.SmallClassNumbers

/-- At the actual Gaussian probe both classical and unitary determinants are certified.
The remaining spectral premise specifies how the admissible representations occur
in these concrete spaces. -/
theorem gaussianStrictSelmerVanishingAtCertifiedProbe
    (pointwise : OneCharU_s)
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hlarge : 2 ^ 31 < ℓ) (hH : ℓ ∣ candidate)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ)
    (w : HeightOneSpectrum (𝓞 GaussianField))
    [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
    (A : ValuationSubring Ω) (σ : G GaussianField Ω)
    (hl : (ℓ : 𝓞 GaussianField) ∉ w.asIdeal) (hA : IsPlaceOver A w)
    (hσ : IsFrob A (normV w) σ)
    (coverage : ∀ ρ : G GaussianField Ω →* GL (Fin 3) (Qbar ℓ),
      Adm3U_s ι 62 2 ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι 62 8 ρ →
      GaussianSpectralTrace (PadicAlgCl ℓ) GaussianPair.evaluation GaussianPair.action (ρ σ).val.trace) :
    Vanish Ω ℓ c 62 := by
  have hunit := GaussianPair.determinantPrimeToCandidateDivisor hH
  exact gaussianStrictSelmerVanishingOfSpectralComparison pointwise Ω hlarge hH c hc ι w A σ hl hA hσ
    GaussianPair.evaluation GaussianPair.action hunit coverage

#print axioms gaussianStrictSelmerVanishingAtCertifiedProbe

end K124
