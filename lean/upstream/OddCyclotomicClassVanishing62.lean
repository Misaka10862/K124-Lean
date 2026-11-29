import RegularClassNumbers62
import EisensteinAtUnobstructedPrime62
import ThreeProbeClassComparisonAbove83

namespace K124

open NumberField Formalism.ConjugateSelfDual GlobalTheory.GalOfCusp
  UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.SmallClassNumbers

/-- The weight-(-62) class component vanishes at all odd primes under
the three spectral comparisons. Small primes use regularity or a
single Eisenstein probe with a verified exact obstruction. -/
theorem cyclotomicWeightComponentEqZeroAtOddPrime62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hOdd : 2 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (ι : Qbar ℓ ≃+* ℂ) (spectra : ProbeSpectra62 Ω ι)
    (C : IntermediateField ℚ Ω) [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (v : cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω ℓ C)) : v = 0 := by
  by_cases hLarge : 83 < ℓ
  · exact cyclotomicWeightComponentEqZeroAbove83 Ω hLarge c hc ι spectra C v
  · rcases smallOddPrimeClassNumberOrUnobstructed62 Fact.out hOdd (le_of_not_gt hLarge) with
      hClass | ⟨hFive, hOb⟩
    · have hReg := isRegularPrimeOfSmallClassNumberList62 hClass
      exact Subtype.ext (classGroupModPrimeEqZeroOfNotDvdClassNumber C
        (notDvdClassNumberOfRegularPrime C hReg) v.val)
    · exact cyclotomicWeightComponentEqZeroAtUnobstructedPrime62 Ω hFive c hc ι spectra hOb C v

theorem primeNotDvdOrderOfCanonicalComparisonAtOddPrime62
    (A : Type) [AddCommGroup A] [Finite A]
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hOdd : 2 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (ι : Qbar ℓ ≃+* ℂ) (spectra : ProbeSpectra62 Ω ι)
    (C : IntermediateField ℚ Ω) [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (comparison : (A ⧸ (ℓ • AddMonoidHom.id A).range) ≃+
      cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω ℓ C)) :
    ¬ ℓ ∣ Nat.card A := by
  intro hd
  obtain ⟨x, hx⟩ := nonzeroModPrimeOfCardDvd A ℓ hd
  have hZero := cyclotomicWeightComponentEqZeroAtOddPrime62 Ω hOdd c hc ι spectra C (comparison x)
  exact hx (comparison.injective (hZero.trans (map_zero comparison).symm))

#print axioms cyclotomicWeightComponentEqZeroAtOddPrime62
#print axioms primeNotDvdOrderOfCanonicalComparisonAtOddPrime62

end K124
