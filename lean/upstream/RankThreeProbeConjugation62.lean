import EisensteinStrictProbe
import ProbeIdealNorm
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClozelCohomology.ContinuousEntryPairings.IsPairingOfIsAutCsd

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc
  UpperTheory.V.SmallClassNumbers

private theorem conjugationFixedOfQuadraticProbeNorm
    {K : Type} [Field K] [NumberField K] [IsCMField K]
    (hr : Module.finrank ℚ K = 2) (q : ℕ)
    (w : HeightOneSpectrum (𝓞 K)) [hw : w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (hNorm : normV w = q ^ 2) :
    UpperTheory.V.Af.Bc.cPl w = w := by
  let Q : Ideal (𝓞 K) := Ideal.span {(q : 𝓞 K)}
  have hle : Q ≤ w.asIdeal := by
    change Ideal.span {(q : 𝓞 K)} ≤ w.asIdeal
    apply Ideal.span_le.2
    rw [Set.singleton_subset_iff]
    have hmem : (q : ℤ) ∈ w.asIdeal.under ℤ := by
      rw [← Ideal.over_def w.asIdeal (Ideal.span {(q : ℤ)})]
      exact Ideal.subset_span (Set.mem_singleton _)
    change (algebraMap ℤ (𝓞 K)) (q : ℤ) ∈ w.asIdeal at hmem
    change (q : 𝓞 K) ∈ w.asIdeal
    rw [map_natCast] at hmem
    exact hmem
  have hWNorm : Ideal.absNorm w.asIdeal = q ^ 2 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact hNorm
  have hQNorm : Q.absNorm = q ^ 2 := by
    change (Ideal.span {(q : 𝓞 K)}).absNorm = _
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hr]
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hWNeZero : Ideal.absNorm w.asIdeal ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot
  have hJNorm : J.absNorm = 1 := by
    apply (mul_right_inj' hWNeZero).mp
    rw [← map_mul, ← hJ, hQNorm, mul_one, hWNorm]
  have hEq : w.asIdeal = Q := by
    rw [hJ, Ideal.absNorm_eq_one_iff.mp hJNorm, ← Ideal.one_eq_top, mul_one]
  apply HeightOneSpectrum.ext
  rw [(GlobalTheory.Mem.Chr.conjPl_iff_comap _ _ _).1
    (conjPl_conjSrc (IsCMField.complexConj K).toRingEquiv w), hEq]
  let e := RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv
  have hMap : Q.map e.symm = Q := by
    change (Ideal.span {(q : 𝓞 K)}).map e.symm.toRingHom = _
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact (Ideal.map_symm (I := Q) e).symm.trans hMap

theorem gaussianProbeConjugationFixed62 (w : HeightOneSpectrum (𝓞 GaussianField))
    [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] :
    UpperTheory.V.Af.Bc.cPl w = w :=
  conjugationFixedOfQuadraticProbeNorm gaussianFinrank 3 w (gaussianProbeIdealNorm w)

theorem eisensteinProbeConjugationFixed62 (q : ℕ) (hq : q ∈ ({2, 5} : Set ℕ))
    (w : HeightOneSpectrum (𝓞 (Kstar 3))) [w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] :
    UpperTheory.V.Af.Bc.cPl w = w :=
  conjugationFixedOfQuadraticProbeNorm
    ((IsCyclotomicExtension.Rat.finrank 3 (Kstar 3)).trans (by decide))
    q w (eisensteinKstarProbeNorm q hq w)

private theorem conjugationFixedAtCyclotomicRamifiedPrime
    {K : Type} [Field K] [NumberField K] [IsCMField K]
    (p k : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ (k + 1)} ℚ K]
    (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    UpperTheory.V.Af.Bc.cPl w = w := by
  let e := RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv
  let u := UpperTheory.V.Af.Bc.cPl w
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
    UpperTheory.V.Af.Bc.cPl w = w := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ GaussianField := by
    change IsCyclotomicExtension {4} ℚ GaussianField
    infer_instance
  exact conjugationFixedAtCyclotomicRamifiedPrime 2 1 w

theorem eisensteinRamifiedConjugationFixed62 (w : HeightOneSpectrum (𝓞 (Kstar 3)))
    [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] :
    UpperTheory.V.Af.Bc.cPl w = w := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : IsCyclotomicExtension {3 ^ (0 + 1)} ℚ (Kstar 3) := by
    change IsCyclotomicExtension {3} ℚ (Kstar 3)
    infer_instance
  exact conjugationFixedAtCyclotomicRamifiedPrime 3 0 w

#print axioms gaussianProbeConjugationFixed62
#print axioms eisensteinProbeConjugationFixed62
#print axioms gaussianRamifiedConjugationFixed62
#print axioms eisensteinRamifiedConjugationFixed62

end K124
