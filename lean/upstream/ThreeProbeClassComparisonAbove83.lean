import ThreeProbeExactReplay62

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace K124

open NumberField Formalism.ConjugateSelfDual GlobalTheory.GalOfCusp
  UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.SmallClassNumbers

/-- Exact determinants and the three spectral comparisons eliminate the
actual weight-`(-62)` cyclotomic class group component above 83. -/
theorem cyclotomicWeightComponentEqZeroAbove83
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (h83 : 83 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (ι : Qbar ℓ ≃+* ℂ) (spectra : ProbeSpectra62 Ω ι)
    (C : IntermediateField ℚ Ω) [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (v : cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω ℓ C)) : v = 0 := by
  apply Subtype.ext
  show v.val = 0
  by_contra hv
  exact notVanishOfClassEigenvectorAbove83 ℓ Ω C h83 c hc
    (cyclotomicClassGroupAction Ω ℓ C) (cyclotomicClassGroupAction_on_prime_class Ω ℓ C)
    v.val hv v.property
    (strictSelmerVanishing62WithVerifiedDeterminants Ω h83 c hc ι spectra)

/-- The mod-prime comparison to the actual cyclotomic class component
rules out every coefficient prime above 83 in the finite group order. -/
theorem primeNotDvdOrderOfCanonicalClassComparisonAbove83
    (A : Type) [AddCommGroup A] [Finite A]
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (h83 : 83 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (ι : Qbar ℓ ≃+* ℂ) (spectra : ProbeSpectra62 Ω ι)
    (C : IntermediateField ℚ Ω) [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (comparison : (A ⧸ (ℓ • AddMonoidHom.id A).range) ≃+
      cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω ℓ C)) :
    ¬ ℓ ∣ Nat.card A := by
  intro hd
  obtain ⟨y, hy⟩ := nonzeroModPrimeOfCardDvd A ℓ hd
  have hZero := cyclotomicWeightComponentEqZeroAbove83 Ω h83 c hc ι spectra C (comparison y)
  exact hy (comparison.injective (hZero.trans (map_zero comparison).symm))

#print axioms cyclotomicWeightComponentEqZeroAbove83
#print axioms primeNotDvdOrderOfCanonicalClassComparisonAbove83

end K124
