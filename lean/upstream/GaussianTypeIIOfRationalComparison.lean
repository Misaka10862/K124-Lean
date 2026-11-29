import TypeIILevelsOfRationalCompatibility
import GaussianClassicalFourierSpans

namespace K124

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.Af

theorem gaussianTypeIIAtThreeOfRationalComparison62
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω] {ℓ n : ℕ} [Fact ℓ.Prime]
    (hOdd : 2 < ℓ) (hThree : 3 ≠ ℓ) (ι : Qbar ℓ ≃+* ℂ)
    (hComp : TypeIIRationalLocalComparison62 Ω ι)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (hAdm : UpperTheory.V.Z.Win.Dn.Adm2A ι 62 8 ρ)
    (A : ValuationSubring Ω) (hA : A.valuation (3 : Ω) < 1) (σ : G K Ω) (hσ : IsFrob A (3 ^ 2) σ)
    (E B : Matrix (Fin n) (Fin n) ℤ) : GaussianSpectralTrace (Qbar ℓ) E B (ρ σ).val.trace :=
  gaussianTypeIISpectralTraceAtThree62 hThree ι ρ hAdm A hA σ hσ
    (gaussianTypeIIReducedNewformOfRationalComparison62 hOdd ι hComp) gaussianClassicalFourierSpans62 E B

#print axioms gaussianTypeIIAtThreeOfRationalComparison62

end K124
