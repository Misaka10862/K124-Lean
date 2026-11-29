import EisensteinUnitaryGroupedCRT2Exact
import EisensteinUnitaryGroupedCRT5Exact
import ThreeProbeSelmerAbove83
import FiniteGroupCanonicalComparison62

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace K124

open NumberField Formalism.ConjugateSelfDual GlobalTheory.GalOfCusp
  UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.SmallClassNumbers

/-- Apply the pointwise tests with both independently checked exact
shifted determinants and the stated spectral coverage. -/
theorem strictSelmerVanishing62WithVerifiedDeterminants
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (h83 : 83 < ℓ)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ)
    (spectra : ProbeSpectra62 Ω ι) : Vanish Ω ℓ c 62 :=
  strictSelmerVanishing62Above83 Ω h83 c hc ι
    EisensteinUnitaryCRT2.exactUnitaryDeterminantGrouped
    EisensteinUnitaryCRT5.exactUnitaryDeterminantGrouped spectra

/-- Apply the verified determinants to the actual cyclotomic class action
under the explicit mod-prime comparison and spectral coverage. -/
theorem primeNotDvdOrderOfCanonicalCyclotomicComparison62Exact
    (A : Type) [AddCommGroup A] [Finite A]
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hLarge : 2 ^ 31 < ℓ)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ)
    (spectra : ProbeSpectra62 Ω ι)
    (C : IntermediateField ℚ Ω) [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (comparison : (A ⧸ (ℓ • AddMonoidHom.id A).range) ≃+
      cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω ℓ C)) :
    ¬ ℓ ∣ Nat.card A :=
  primeNotDvdOrderOfCanonicalCyclotomicComparison62 A Ω hLarge c hc ι
    EisensteinUnitaryCRT2.exactUnitaryDeterminantGrouped
    EisensteinUnitaryCRT5.exactUnitaryDeterminantGrouped spectra C comparison

#print axioms strictSelmerVanishing62WithVerifiedDeterminants
#print axioms primeNotDvdOrderOfCanonicalCyclotomicComparison62Exact

end K124
