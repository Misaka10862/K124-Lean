import EisensteinStrictProbe
import EisensteinProbeObstructions
import GaussianCertifiedProbe
import FrobeniusProbeExists

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
  UpperTheory.V.Z.J UpperTheory.V.SmallClassNumbers

/-- The three spectral comparison statements needed by the degree-124
calculation. Each comparison uses the admissibility predicate from the
pointwise Selmer inequality and the concrete matrices for that prime. -/
structure ProbeSpectra62 (Ω : Type) [Field Ω] [Algebra ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsAlgClosure GaussianField Ω]
    [IsScalarTower ℚ (Kstar 3) Ω] [IsScalarTower ℚ GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) : Prop where
  atTwo : ∀ (w : HeightOneSpectrum (𝓞 (Kstar 3)))
      [w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] (A : ValuationSubring Ω)
      (σ : G (Kstar 3) Ω), (ℓ : 𝓞 (Kstar 3)) ∉ w.asIdeal → IsPlaceOver A w →
      IsFrob A (normV w) σ → ∀ ρ : G (Kstar 3) Ω →* GL (Fin 3) (Qbar ℓ),
      Adm3U_s ι 62 2 ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι 62 6 ρ →
      EisensteinSpectralTraceAtTwo (PadicAlgCl ℓ) (ρ σ).val.trace
  atFive : ∀ (w : HeightOneSpectrum (𝓞 (Kstar 3)))
      [w.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})] (A : ValuationSubring Ω)
      (σ : G (Kstar 3) Ω), (ℓ : 𝓞 (Kstar 3)) ∉ w.asIdeal → IsPlaceOver A w →
      IsFrob A (normV w) σ → ∀ ρ : G (Kstar 3) Ω →* GL (Fin 3) (Qbar ℓ),
      Adm3U_s ι 62 2 ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι 62 6 ρ →
      EisensteinSpectralTraceAtFive (PadicAlgCl ℓ) (ρ σ).val.trace
  atThree : ∀ (w : HeightOneSpectrum (𝓞 GaussianField))
      [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] (A : ValuationSubring Ω)
      (σ : G GaussianField Ω), (ℓ : 𝓞 GaussianField) ∉ w.asIdeal → IsPlaceOver A w →
      IsFrob A (normV w) σ → ∀ ρ : G GaussianField Ω →* GL (Fin 3) (Qbar ℓ),
      Adm3U_s ι 62 2 ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι 62 8 ρ →
      GaussianSpectralTrace (PadicAlgCl ℓ) GaussianPair.evaluation GaussianPair.action (ρ σ).val.trace

/-- A weight-62 strict Selmer class must vanish once the three spectral
comparisons and the two exact shifted determinants have been proved. -/
theorem strictSelmerVanishing62OfProbeSpectra
    (pointwise : OneCharU_s)
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hLarge : 2 ^ 31 < ℓ)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ)
    (hDet2 : EisensteinUnitaryCRT2.shifted.det = EisensteinUnitaryCRT2.expected)
    (hDet5 : EisensteinUnitaryCRT5.shifted.det = EisensteinUnitaryCRT5.expected)
    (spectra : ProbeSpectra62 Ω ι) : Vanish Ω ℓ c 62 := by
  have hp : ℓ.Prime := Fact.out
  have hp' : IsPrime ℓ := ⟨hp.two_le, fun _ h => (Nat.dvd_prime hp).mp h⟩
  have hbound : 5 < ℓ := (by decide : 5 < 2 ^ 31).trans hLarge
  have hne : ℓ ≠ 2 := by omega
  have htwo : 2 ≠ ℓ := by omega
  have hfive : 5 ≠ ℓ := by omega
  have hthree : 3 ≠ ℓ := by omega
  by_contra hnonzero
  obtain ⟨w2, A2, σ2, hw2, hl2, hA2, hσ2⟩ :=
    existsArithmeticFrobeniusProbe (Kstar 3) Ω Nat.prime_two hp htwo
  let : w2.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := hw2
  obtain ⟨ρ2, hρ2, ht2⟩ := eisensteinStrictProbe62 pointwise Ω hLarge c hc ι
    2 (by simp) w2 A2 σ2 hl2 hA2 hσ2 hnonzero
  have hd2 := eisensteinObstructionAtTwo hne hDet2 _ (spectra.atTwo w2 A2 σ2 hl2 hA2 hσ2 ρ2 hρ2) ht2
  obtain ⟨w5, A5, σ5, hw5, hl5, hA5, hσ5⟩ :=
    existsArithmeticFrobeniusProbe (Kstar 3) Ω (by decide : Nat.Prime 5) hp hfive
  let : w5.asIdeal.LiesOver (Ideal.span {(5 : ℤ)}) := hw5
  obtain ⟨ρ5, hρ5, ht5⟩ := eisensteinStrictProbe62 pointwise Ω hLarge c hc ι
    5 (by simp) w5 A5 σ5 hl5 hA5 hσ5 hnonzero
  have hd5 := eisensteinObstructionAtFive hne hDet5 _ (spectra.atFive w5 A5 σ5 hl5 hA5 hσ5 ρ5 hρ5) ht5
  have hCandidate := largePrimeDvdCandidate hp' hLarge hd2 hd5
  obtain ⟨w3, A3, σ3, hw3, hl3, hA3, hσ3⟩ :=
    existsArithmeticFrobeniusProbe GaussianField Ω Nat.prime_three hp hthree
  let : w3.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := hw3
  exact hnonzero (gaussianStrictSelmerVanishingAtCertifiedProbe pointwise Ω hLarge hCandidate c hc ι
    w3 A3 σ3 hl3 hA3 hσ3 (spectra.atThree w3 A3 σ3 hl3 hA3 hσ3))

#print axioms strictSelmerVanishing62OfProbeSpectra

end K124
