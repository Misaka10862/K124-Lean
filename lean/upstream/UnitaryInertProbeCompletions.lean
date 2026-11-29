import RankThreeRamifiedCompletionIwasawa
import UnitaryInertWittBasis
import UnitaryNeighborIntegerCoordinates
import UnitaryInertProbeIdeals

/-! The actual Gaussian and Eisenstein completions at the three inert
probe primes admit the integral Witt frames used for the Hecke double coset. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField IsDedekindDomain HeightOneSpectrum Formalism.UG
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af.Bc
open GlobalTheory.CuspRep GroundTheory.Global
open scoped Cyclotomic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {K : Type} [Field K] [NumberField K]

theorem principalProbePlace_liesOver (q : ℕ) (hq : q.Prime)
    (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime) :
    (principalProbePlace K q hq.ne_zero hp).asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := by
  let v := principalProbePlace K q hq.ne_zero hp
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  letI : Fact q.Prime := ⟨hq⟩
  have hP : p.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  letI : v.asIdeal.IsPrime := v.isPrime
  have hPrime : (v.asIdeal.comap (algebraMap ℤ (𝓞 K))).IsPrime := Ideal.IsPrime.comap _
  constructor
  change p = v.asIdeal.comap (algebraMap ℤ (𝓞 K))
  refine hP.eq_of_le hPrime.ne_top (Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_))
  change (algebraMap ℤ (𝓞 K)) (q : ℤ) ∈ v.asIdeal
  rw [map_natCast]
  exact Ideal.mem_span_singleton_self _

variable [IsCMField K]

theorem principalProbePlace_conjugation (q : ℕ) (hq : q ≠ 0)
    (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime) :
    let v := principalProbePlace K q hq hp
    cPl v = v := by
  let v := principalProbePlace K q hq hp
  let e := RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv
  have he : (cPl v).asIdeal = v.asIdeal.comap e.toRingHom :=
    (GlobalTheory.Mem.Chr.conjPl_iff_comap _ _ _).1
      (conjPl_conjSrc (IsCMField.complexConj K).toRingEquiv v)
  have hMap : v.asIdeal.map e.symm.toRingHom = v.asIdeal := by
    change (Ideal.span {(q : 𝓞 K)}).map e.symm.toRingHom = Ideal.span {(q : 𝓞 K)}
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  apply HeightOneSpectrum.ext
  exact he.trans ((Ideal.map_symm (I := v.asIdeal) e).symm.trans hMap)

/-- An integral basis of the standard lattice whose Gram matrix is minus
the rank-three antidiagonal form. -/
def HasIntegralWittBasisAt (v : HeightOneSpectrum (𝓞 K)) (h : cPl v = v) : Prop :=
  let σ := cmConjAtFixedCompletion v h
  let σv := valued_cmConjAtFixedCompletion v h
  ∃ T : GL (Fin 3) (intL (v.adicCompletion K)),
    cT (integralConjugation σ σv) T.val * T.val = -antiHermitianGram3 _

theorem gaussianProbePlace_conjugation : cPl gaussianProbePlace = gaussianProbePlace :=
  principalProbePlace_conjugation (K := GaussianField) 3 (by decide) gaussianProbeIdeal_prime

theorem eisensteinProbePlace_conjugation (q : ℕ) (hq : q = 2 ∨ q = 5) :
    cPl (eisensteinProbePlace q hq) = eisensteinProbePlace q hq :=
  principalProbePlace_conjugation (K := Kstar 3) q
    (by rcases hq with rfl | rfl <;> decide) (eisensteinProbeIdeal_prime q hq)

/-- At the Gaussian inert probe the rational 3-adic hyperbolic pair already
lies in the actual integral completion. -/
theorem gaussianProbe_hasWittBasis : HasIntegralWittBasisAt gaussianProbePlace gaussianProbePlace_conjugation := by
  let v := gaussianProbePlace
  let h := gaussianProbePlace_conjugation
  let p : Nat.Primes := ⟨3, Nat.prime_three⟩
  letI : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩
  letI : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) :=
    principalProbePlace_liesOver (K := GaussianField) 3 Nat.prime_three gaussianProbeIdeal_prime
  let σ := cmConjAtFixedCompletion v h
  let σv := valued_cmConjAtFixedCompletion v h
  let σI := integralConjugation σ σv
  let j := padicBaseIntegersAtPlace v p
  change ∃ T : GL (Fin 3) (intL (v.adicCompletion GaussianField)),
    cT σI T.val * T.val = -antiHermitianGram3 _
  exact eisensteinIntegralBasisOfPadicMap3 σI
    (fun x => Subtype.ext (cmConjAtFixedCompletion_involutive v h x)) j
    (fun x => Subtype.ext (cmConjAtFixedCompletion_fixesPadicIntegers v h p x))

/-- The local image of the Eisenstein generator supplies the trace-one
element, including in residue characteristic two. -/
theorem eisensteinProbe_hasWittBasis (q : ℕ) (hq : q = 2 ∨ q = 5) :
    HasIntegralWittBasisAt (eisensteinProbePlace q hq) (eisensteinProbePlace_conjugation q hq) := by
  let E := Kstar 3
  let v := eisensteinProbePlace q hq
  let h := eisensteinProbePlace_conjugation q hq
  have hPrime : q.Prime := by rcases hq with rfl | rfl <;> decide
  let p : Nat.Primes := ⟨q, hPrime⟩
  letI : Fact q.Prime := ⟨hPrime⟩
  letI : v.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    principalProbePlace_liesOver (K := E) q hPrime (eisensteinProbeIdeal_prime q hq)
  let σ := cmConjAtFixedCompletion v h
  let σv := valued_cmConjAtFixedCompletion v h
  let σI := integralConjugation σ σv
  let j := padicBaseIntegersAtPlace v p
  let β : Coeff (-1) →+* intL (v.adicCompletion E) :=
    (algebraMap (𝓞 E) (v.adicCompletionIntegers E)).comp eisensteinIntegerCoordinates.toRingHom
  let ζ : Coeff (-1) := QuadraticAlgebra.omega
  let z := β ζ
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by decide
  have hζc : star ζ = -1 - ζ := by decide
  have hz : z ^ 2 + z + 1 = 0 := by
    simpa only [map_pow, map_add, map_one, map_zero] using congrArg β hζ
  have hzMap (x : Coeff (-1)) : ((β x : intL (v.adicCompletion E)) : v.adicCompletion E) =
      algebraMap E (v.adicCompletion E) (coefficientEmbedding eisensteinIntegerCoordinates x) := by
    change algebraMap (𝓞 E) (v.adicCompletion E) (eisensteinIntegerCoordinates x) = _
    exact IsScalarTower.algebraMap_apply (𝓞 E) E (v.adicCompletion E) _
  have hConj (x : Coeff (-1)) : σI (β x) = β (star x) := by
    apply Subtype.ext
    change cmConjAtFixedCompletion v h (β x : v.adicCompletion E) = (β (star x) : v.adicCompletion E)
    rw [hzMap, hzMap, cmConjAtFixedCompletion_above, eisensteinIntegerCoordinates_conj]
  have hσz : σI z = -1 - z := by
    change σI (β ζ) = _
    rw [hConj, hζc, map_sub, map_neg, map_one]
  have hσσ (x : intL (v.adicCompletion E)) : σI (σI x) = x :=
    Subtype.ext (cmConjAtFixedCompletion_involutive v h x)
  have hj (x : ℤ_[q]) : σI (j x) = j x :=
    Subtype.ext (cmConjAtFixedCompletion_fixesPadicIntegers v h p x)
  change ∃ T : GL (Fin 3) (intL (v.adicCompletion E)), cT σI T.val * T.val = -antiHermitianGram3 _
  rcases hq with rfl | rfl
  · exact eisensteinInertWittBasisTwo σI hσσ j hj z hz hσz
  · exact eisensteinInertWittBasisFive σI hσσ j hj z hz hσz

#print axioms principalProbePlace_liesOver
#print axioms principalProbePlace_conjugation
#print axioms gaussianProbe_hasWittBasis
#print axioms eisensteinProbe_hasWittBasis

end

end K124.UnitaryNeighbors
