import ThreeProbeSelmer
import StrictProbesAbove83
import GaussianTraceWithPrimeUnits62
import Development.AutomorphicArithmetic.AutomorphicVarieties.SmallClassNumbers.CorGKOf

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
  UpperTheory.V.Z.J UpperTheory.V.SmallClassNumbers
open scoped Pointwise

/-- With the actual spectral comparisons and exact Eisenstein determinants,
the strict Selmer group vanishes at every coefficient prime above 83. -/
theorem strictSelmerVanishing62Above83
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (h83 : 83 < ℓ)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ)
    (hDet2 : EisensteinUnitaryCRT2.shifted.det = EisensteinUnitaryCRT2.expected)
    (hDet5 : EisensteinUnitaryCRT5.shifted.det = EisensteinUnitaryCRT5.expected)
    (spectra : ProbeSpectra62 Ω ι) : Vanish Ω ℓ c 62 := by
  have hp : ℓ.Prime := Fact.out
  have hne : ℓ ≠ 2 := by omega
  have htwo : 2 ≠ ℓ := by omega
  have hfive : 5 ≠ ℓ := by omega
  have hthree : 3 ≠ ℓ := by omega
  by_contra hnonzero
  obtain ⟨w2, A2, σ2, hw2, hl2, hA2, hσ2⟩ :=
    existsArithmeticFrobeniusProbe (Kstar 3) Ω Nat.prime_two hp htwo
  let : w2.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := hw2
  obtain ⟨ρ2, hρ2, ht2⟩ := eisensteinStrictProbeAbove83 pointwise Ω h83 c hc ι
    2 (by simp) w2 A2 σ2 hl2 hA2 hσ2 hnonzero
  have hd2 := eisensteinObstructionAtTwo hne hDet2 _ (spectra.atTwo w2 A2 σ2 hl2 hA2 hσ2 ρ2 hρ2) ht2
  obtain ⟨w5, A5, σ5, hw5, hl5, hA5, hσ5⟩ :=
    existsArithmeticFrobeniusProbe (Kstar 3) Ω (by decide : Nat.Prime 5) hp hfive
  let : w5.asIdeal.LiesOver (Ideal.span {(5 : ℤ)}) := hw5
  obtain ⟨ρ5, hρ5, ht5⟩ := eisensteinStrictProbeAbove83 pointwise Ω h83 c hc ι
    5 (by simp) w5 A5 σ5 hl5 hA5 hσ5 hnonzero
  have hd5 := eisensteinObstructionAtFive hne hDet5 _ (spectra.atFive w5 A5 σ5 hl5 hA5 hσ5 ρ5 hρ5) ht5
  have units := gaussianProbePrimeUnitsOfCandidate (gaussianCandidateCoverAbove83 hp h83 hd2 hd5)
  obtain ⟨w3, A3, σ3, hw3, hl3, hA3, hσ3⟩ :=
    existsArithmeticFrobeniusProbe GaussianField Ω Nat.prime_three hp hthree
  let : w3.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := hw3
  obtain ⟨ρ3, hρ3, ht3⟩ := gaussianStrictProbeAbove83 pointwise Ω h83 c hc ι
    w3 A3 σ3 hl3 hA3 hσ3 hnonzero
  exact (not_lt_of_ge (gaussianTraceNormLowerBoundOfPrimeUnits62 units _
    (spectra.atThree w3 A3 σ3 hl3 hA3 hσ3 ρ3 hρ3))) ht3

#print axioms strictSelmerVanishing62Above83

end K124
