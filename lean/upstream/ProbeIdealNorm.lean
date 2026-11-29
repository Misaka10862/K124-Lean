import ProbePrimes
import ReciprocityTheory.GaloisValuations.Global

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal

private theorem normVOfInertiaDegreeTwo {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (q : ℕ) (w : HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (hd : (Ideal.span {(q : ℤ)}).inertiaDegIn (𝓞 K) = 2) : normV w = q ^ 2 := by
  have hdeg : w.asIdeal.inertiaDeg ℤ = 2 := by
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(q : ℤ)}) w.asIdeal Gal(K/ℚ)]
    exact hd
  have hnorm := (Ideal.pow_inertiaDeg q w.asIdeal).symm
  rwa [hdeg, Ideal.absNorm_apply, Submodule.cardQuot_apply] at hnorm

/-- The residue cardinality appearing in Frobenius at the Gaussian probe. -/
theorem gaussianProbeIdealNorm (w : HeightOneSpectrum (𝓞 GaussianField))
    [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] : normV w = 3 ^ 2 := by
  let : IsGalois ℚ GaussianField := IsCyclotomicExtension.isGalois {4} ℚ GaussianField
  exact normVOfInertiaDegreeTwo 3 w gaussianPrimeThree.1

/-- The residue cardinalities for the two third-cyclotomic probes. -/
theorem eisensteinProbeIdealNorm (q : ℕ) (hq : q ∈ ({2, 5} : Set ℕ))
    (w : HeightOneSpectrum (𝓞 EisensteinCyclotomicField))
    [w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] : normV w = q ^ 2 := by
  let : IsGalois ℚ EisensteinCyclotomicField :=
    IsCyclotomicExtension.isGalois {3} ℚ EisensteinCyclotomicField
  exact normVOfInertiaDegreeTwo q w (eisensteinPrimesTwoAndFive q hq).1

#print axioms gaussianProbeIdealNorm
#print axioms eisensteinProbeIdealNorm

end K124
