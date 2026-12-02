import ActualCMCompletionCore5
import ActualEisensteinField5

/-! The original ramified-place fixedness proofs, separated from the inert
probe and strict Selmer dependencies. `cPl` is expanded definitionally. -/
namespace K124
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V

private theorem conjugationFixedAtCyclotomicRamifiedPrime
    {K : Type} [Field K] [NumberField K] [IsCMField K]
    (p k : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ (k + 1)} ℚ K]
    (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    conjSrc (IsCMField.complexConj K).toRingEquiv w = w := by
  let e := RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv
  let u := conjSrc (IsCMField.complexConj K).toRingEquiv w
  have hu : u.asIdeal = w.asIdeal.comap e.toRingHom :=
    (GlobalTheory.Mem.Chr.conjPl_iff_comap _ _ _).1
      (conjPl_conjSrc (IsCMField.complexConj K).toRingEquiv w)
  letI : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    constructor
    change Ideal.span {(p : ℤ)} = u.asIdeal.comap (algebraMap ℤ (𝓞 K))
    have he : e.toRingHom.comp (algebraMap ℤ (𝓞 K)) = algebraMap ℤ (𝓞 K) := by
      ext z
      simp
    rw [hu, Ideal.comap_comap, he]
    exact Ideal.over_def w.asIdeal (Ideal.span {(p : ℤ)})
  letI : u.asIdeal.IsPrime := u.isPrime
  letI : w.asIdeal.IsPrime := w.isPrime
  apply HeightOneSpectrum.ext
  change u.asIdeal = w.asIdeal
  have hz := IsCyclotomicExtension.zeta_spec (p ^ (k + 1)) ℚ K
  exact (IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver p k K hz u.asIdeal).trans
    (IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver p k K hz w.asIdeal).symm

theorem gaussianRamifiedConjugationFixed62 (w : HeightOneSpectrum (𝓞 GaussianField))
    [w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] :
    conjSrc (IsCMField.complexConj GaussianField).toRingEquiv w = w := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ GaussianField := by
    change IsCyclotomicExtension {4} ℚ GaussianField
    infer_instance
  exact conjugationFixedAtCyclotomicRamifiedPrime 2 1 w

theorem eisensteinRamifiedConjugationFixed62 (w : HeightOneSpectrum (𝓞 (Kstar 3)))
    [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] :
    conjSrc (IsCMField.complexConj (Kstar 3)).toRingEquiv w = w := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : IsCyclotomicExtension {3 ^ (0 + 1)} ℚ (Kstar 3) := by
    change IsCyclotomicExtension {3} ℚ (Kstar 3)
    infer_instance
  exact conjugationFixedAtCyclotomicRamifiedPrime 3 0 w

/-- The original Gaussian skew element proof, exposed for the separate dyadic
completion root.  This is an equality in the field, not an assertion that
`1 / 2` is integral at the dyadic place. -/
theorem gaussianI_negatedByConjugation5 :
    IsCMField.complexConj GaussianField gaussianI = -gaussianI := by
  let f : GaussianField →+* ℂ := Classical.choice inferInstance
  have h : (f gaussianI) ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, gaussianI_sq, map_neg, map_one, Complex.I_sq]
  apply f.injective
  rw [IsCMField.complexEmbedding_complexConj, map_neg]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;>
    simp [h, Complex.conj_I]

#print axioms gaussianRamifiedConjugationFixed62
#print axioms eisensteinRamifiedConjugationFixed62
#print axioms gaussianI_negatedByConjugation5
end K124
