import CyclotomicResidueRestriction436
import StacksFrontier.RingTheory.Henselian.FiniteEtale

open CategoryTheory NumberField IsDedekindDomain IsLocalRing
noncomputable section
namespace K124.Native436

/-- Finite étale algebras over the actual completed valuation ring are equivalent
to finite étale algebras over its actual residue field, by reduction. -/
def valuationFiniteEtaleEquiv (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    CommAlgCat.FiniteEtale (v.adicCompletionIntegers K) ≌
      CommAlgCat.FiniteEtale (ResidueField (v.adicCompletionIntegers K)) := by
  let A := v.adicCompletionIntegers K
  let : IsAdicComplete (maximalIdeal A) A := GlobalTheory.SelfDualGenus.isAdicComplete_adicCompletionIntegers v
  let : HenselianLocalRing A := henselianLocalRing_of_isAdicComplete_maximalIdeal A
  exact (CommAlgCat.FiniteEtale.baseChange.{0,0,0} A (ResidueField A)).asEquivalence

/-- A map of the reduced algebras lifts uniquely on each pair of finite étale
neighborhoods. -/
theorem valuationFiniteEtale_lift_unique (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (B C : CommAlgCat.FiniteEtale (v.adicCompletionIntegers K)) :
    Function.Bijective (fun f : B ⟶ C => (valuationFiniteEtaleEquiv K v).functor.map f) :=
  (valuationFiniteEtaleEquiv K v).fullyFaithfulFunctor.homEquiv.bijective

#print axioms valuationFiniteEtaleEquiv
#print axioms valuationFiniteEtale_lift_unique
end K124.Native436
