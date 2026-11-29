import QuillenFreeZ
import FiniteAbelianPrimeQuotient
import RationalH2FromProbeSpectra62

namespace K124

open NumberField Formalism.ConjugateSelfDual GlobalTheory.GalOfCusp
  GroundTheory.ProfCoh UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.SmallClassNumbers

local notation "ℚ̄" => AlgebraicClosure ℚ

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

/-- The degree-124 Quillen group is trivial if its finite order has no
two-primary part and no odd prime divisor. -/
theorem integerK124SubsingletonOfPrimeExclusion [Finite IntegerK124]
    (atTwo : ¬ 2 ∣ Nat.card IntegerK124)
    (atOdd : ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → ¬ ℓ ∣ Nat.card IntegerK124) :
    Subsingleton IntegerK124 := by
  have hOne : Nat.card IntegerK124 = 1 := by
    by_contra h
    obtain ⟨ℓ, hp, hd⟩ := Nat.exists_prime_and_dvd h
    rcases lt_or_eq_of_le hp.two_le with hlt | heq
    · exact atOdd ℓ hp hlt hd
    · subst ℓ
      exact atTwo hd
  exact (Nat.card_eq_one_iff_unique.mp hOne).1

/-- At an odd prime the concrete continuous cohomology comparison makes
the three-probe spectral vanishing rule out that prime in the actual
degree-124 Quillen group. -/
theorem integerK124OddPrimeNotDvdOfProbeSpectra [Finite IntegerK124]
    [Algebra (Kstar 3) ℚ̄] [IsScalarTower ℚ (Kstar 3) ℚ̄] [IsAlgClosure (Kstar 3) ℚ̄]
    [Algebra GaussianField ℚ̄] [IsScalarTower ℚ GaussianField ℚ̄] [IsAlgClosure GaussianField ℚ̄]
    (ℓ : ℕ) [Fact ℓ.Prime] (hOdd : 2 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (ι : Qbar ℓ ≃+* ℂ) (spectra : ProbeSpectra62 ℚ̄ ι)
    (C : IntermediateField ℚ ℚ̄) [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (comparison : (IntegerK124 ⧸ (ℓ • AddMonoidHom.id IntegerK124).range) ≃+
      cohomology (gsCyclotomicTwist (K := rationalBaseField) (rationalPrimeSet ℓ) ℓ
        (rationalPrimeSet_contains ℓ) 63) 2) :
    ¬ ℓ ∣ Nat.card IntegerK124 := by
  intro hDvd
  obtain ⟨x, hx⟩ := nonzeroModPrimeOfCardDvd IntegerK124 ℓ hDvd
  have hH2 := rationalCyclotomicH2Twist63SubsingletonOfProbeSpectra ℓ hOdd c hc ι spectra C
  exact hx (comparison.injective (hH2.elim (comparison x) (comparison 0)))

#print axioms integerK124SubsingletonOfPrimeExclusion
#print axioms integerK124OddPrimeNotDvdOfProbeSpectra

end K124
