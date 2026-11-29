import RationalCyclotomicCohomologyTwo63
import OddCyclotomicClassVanishing62

namespace K124

open NumberField Formalism.ConjugateSelfDual GlobalTheory.GalOfCusp
  GroundTheory.ProfCoh UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.SmallClassNumbers

local notation "ℚ̄" => AlgebraicClosure ℚ

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

/-- The three spectral comparisons give continuous degree-two vanishing
for the concrete rational Tate twist at every odd coefficient prime. -/
theorem rationalCyclotomicH2Twist63SubsingletonOfProbeSpectra
    [Algebra (Kstar 3) ℚ̄] [IsScalarTower ℚ (Kstar 3) ℚ̄] [IsAlgClosure (Kstar 3) ℚ̄]
    [Algebra GaussianField ℚ̄] [IsScalarTower ℚ GaussianField ℚ̄] [IsAlgClosure GaussianField ℚ̄]
    (ℓ : ℕ) [Fact ℓ.Prime] (hOdd : 2 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (ι : Qbar ℓ ≃+* ℂ) (spectra : ProbeSpectra62 ℚ̄ ι)
    (C : IntermediateField ℚ ℚ̄) [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C] :
    Subsingleton (cohomology (gsCyclotomicTwist (K := rationalBaseField) (rationalPrimeSet ℓ) ℓ (rationalPrimeSet_contains ℓ) 63) 2) :=
  rationalCyclotomicH2Twist63SubsingletonOfClassWeightZero ℓ hOdd C
    (cyclotomicWeightComponentEqZeroAtOddPrime62 ℚ̄ hOdd c hc ι spectra C)

#print axioms rationalCyclotomicH2Twist63SubsingletonOfProbeSpectra

end K124
