import RationalCyclotomicCohomologyTwo63
import CyclotomicWeightOfResidueCertificate
import IntegerK124AuxiliaryChoices
import IntegerK124EtaleEndpoint

namespace K124
open NumberField GroundTheory.ProfCoh
noncomputable section

/-- The actual restricted Galois H² group from the degree-124 reduction. -/
abbrev rationalRestrictedH2Weight63 (p : ℕ) [Fact p.Prime] :=
  cohomology (gsCyclotomicTwist (K := rationalBaseField)
    (rationalPrimeSet p) p (rationalPrimeSet_contains p) 63) 2

/-- Plus-class-number indivisibility suffices for the odd-prime Galois
cohomology vanishing; the input refers to the indicated actual real subfield. -/
theorem rationalRestrictedH2Weight63_trivial_of_plusClassNumber
    (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (C : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField C]
    [IsCyclotomicExtension {p} ℚ C] [Normal ℚ C] [IsCMField C]
    (hplus : ¬ p ∣ classNumber (maximalRealSubfield C)) :
    Subsingleton (rationalRestrictedH2Weight63 p) :=
  rationalCyclotomicH2Twist63SubsingletonOfClassWeightZero p hp C
    (cyclotomicWeightNeg62_zero_of_plusClassNumber _ p C hp hplus)

/-- A nonsingular checked circular-unit residue matrix gives the actual
Galois vanishing at its coefficient prime, including beyond the small range. -/
theorem rationalRestrictedH2Weight63_trivial_of_residueCertificate
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : 2 < p)
    (cert : Fermat.Irregular.CircularUnitResidues.Certificate p q) (hdet : cert.matrix.det ≠ 0) :
    Subsingleton (rationalRestrictedH2Weight63 p) := by
  obtain ⟨_, _, _, C, hN, hC, hG⟩ := existsAuxiliaryDataAtPrime p
  let : NumberField C := hN
  let : IsCyclotomicExtension {p} ℚ C := hC
  let : Normal ℚ C := hG
  exact rationalCyclotomicH2Twist63SubsingletonOfClassWeightZero p hp C
    (cyclotomicWeightNeg62_zero_of_residueCertificate _ p q hp cert hdet C)

/-- At every regular odd coefficient prime the full residue class group already
vanishes, so the actual cohomological reduction requires no spectral input. -/
theorem rationalRestrictedH2Weight63_trivial_of_regularPrime
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (hreg : IsRegularPrime p) :
    Subsingleton (rationalRestrictedH2Weight63 p) := by
  obtain ⟨_, _, _, C, hN, hC, hG⟩ := existsAuxiliaryDataAtPrime p
  let : NumberField C := hN
  let : IsCyclotomicExtension {p} ℚ C := hC
  let : Normal ℚ C := hG
  apply rationalCyclotomicH2Twist63SubsingletonOfClassWeightZero p hp C
  intro v
  apply Subtype.ext
  exact (cyclotomicResidueQuotientSubsingletonOfRegularPrime p C hreg).elim v.val 0

/-- No coefficient-field, spectral or cohomology-comparison hypothesis
is required for the restricted Galois calculation at odd primes below 100. -/
theorem rationalRestrictedH2Weight63_trivial_below100
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (h100 : p < 100) :
    Subsingleton (rationalRestrictedH2Weight63 p) := by
  obtain ⟨_, _, _, C, hN, hC, hG⟩ := existsAuxiliaryDataAtPrime p
  let : NumberField C := hN
  let : IsCyclotomicExtension {p} ℚ C := hC
  let : Normal ℚ C := hG
  exact rationalCyclotomicH2Twist63SubsingletonOfClassWeightZero p hp C
    (cyclotomicWeightNeg62_zero_below100 _ p C hp h100)

/-- Combining actual Quillen/étale comparison injections and actual Galois/étale
comparison surjections with the checked small-prime range leaves restricted
Galois vanishing to be proved only at irregular coefficient primes at least 100. -/
theorem integerK124SubsingletonOfComparisonsAndHighIrregularVanishing
    (hfg : AddGroup.FG IntegerK124)
    (hTwo : ∀ x : IntegerK124, (2 : ℕ) • x = 0 → x = 0)
    (quillen : ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      NsmulQuotient p IntegerK124 →+ integerEtaleH2Twist63 p)
    (hq : ∀ (p : ℕ) [Fact p.Prime] (h : 2 < p), Function.Injective (quillen p h))
    (galois : ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      rationalRestrictedH2Weight63 p →+ integerEtaleH2Twist63 p)
    (hg : ∀ (p : ℕ) [Fact p.Prime] (h : 2 < p), Function.Surjective (galois p h))
    (high : ∀ (p : ℕ) [Fact p.Prime], 100 ≤ p → ¬ IsRegularPrime p →
      Subsingleton (rationalRestrictedH2Weight63 p)) :
    Subsingleton IntegerK124 := by
  apply integerK124SubsingletonOfEtaleComparisonsWithoutRationalVanishing hfg hTwo quillen hq
  intro p _ hp
  have hs : Subsingleton (rationalRestrictedH2Weight63 p) :=
    by
      by_cases hsmall : p < 100
      · exact rationalRestrictedH2Weight63_trivial_below100 p hp hsmall
      by_cases hreg : IsRegularPrime p
      · exact rationalRestrictedH2Weight63_trivial_of_regularPrime p hp hreg
      exact high p (Nat.le_of_not_gt hsmall) hreg
  refine ⟨fun a b => ?_⟩
  obtain ⟨u, rfl⟩ := hg p hp a
  obtain ⟨v, rfl⟩ := hg p hp b
  exact congrArg (galois p hp) (hs.elim u v)

#print axioms rationalRestrictedH2Weight63_trivial_of_plusClassNumber
#print axioms rationalRestrictedH2Weight63_trivial_of_residueCertificate
#print axioms rationalRestrictedH2Weight63_trivial_of_regularPrime
#print axioms rationalRestrictedH2Weight63_trivial_below100
#print axioms integerK124SubsingletonOfComparisonsAndHighIrregularVanishing
end
end K124
