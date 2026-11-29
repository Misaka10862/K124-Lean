import CyclotomicClassGroupAction
import FiniteGroupCyclotomicComparison62

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace K124

open NumberField Formalism.ConjugateSelfDual GlobalTheory.GalOfCusp
  UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.SmallClassNumbers

/-- The prime is excluded when the mod-prime group quotient is isomorphic
to the weight-`(-62)` space for the actual cyclotomic class group action. -/
theorem primeNotDvdOrderOfCanonicalCyclotomicComparison62
    (A : Type) [AddCommGroup A] [Finite A]
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hLarge : 2 ^ 31 < ℓ)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ)
    (hDet2 : EisensteinUnitaryCRT2.shifted.det = EisensteinUnitaryCRT2.expected)
    (hDet5 : EisensteinUnitaryCRT5.shifted.det = EisensteinUnitaryCRT5.expected)
    (spectra : ProbeSpectra62 Ω ι)
    (C : IntermediateField ℚ Ω) [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (comparison : (A ⧸ (ℓ • AddMonoidHom.id A).range) ≃+
      cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω ℓ C)) :
    ¬ ℓ ∣ Nat.card A :=
  primeNotDvdOrderOfCyclotomicComparison62 A Ω hLarge c hc ι hDet2 hDet5 spectra C
    (cyclotomicClassGroupAction Ω ℓ C) (cyclotomicClassGroupAction_on_prime_class Ω ℓ C) comparison

#print axioms primeNotDvdOrderOfCanonicalCyclotomicComparison62

end K124
