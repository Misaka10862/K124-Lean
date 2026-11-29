import PadicProbeHeightLifts
import UnitaryInertProbeCompletions
import UnitaryProbePowerDivisibility
import ProbeHeightDivisibility

/-! Reference isotropic points in the actual completed lattices for the three inert probes. -/

namespace K124.UnitaryNeighbors

open Formalism.UG NumberField IsDedekindDomain HeightOneSpectrum
open UpperTheory.V UpperTheory.V.Af.Bc

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

private def completedCoordinates {K : Type} [Field K] [NumberField K] {b : ℤ}
    (v : HeightOneSpectrum (𝓞 K)) (e : Coeff b ≃+* 𝓞 K) :
    Coeff b →+* v.adicCompletionIntegers K :=
  (algebraMap (𝓞 K) (v.adicCompletionIntegers K)).comp e.toRingHom

private theorem completedCoordinates_conj {K : Type} [Field K] [NumberField K] [IsCMField K] {b : ℤ}
    (v : HeightOneSpectrum (𝓞 K)) (h : cPl v = v) (e : Coeff b ≃+* 𝓞 K)
    (he : ∀ a, coefficientEmbedding e (star a) = IsCMField.complexConj K (coefficientEmbedding e a))
    (a : Coeff b) :
    integralConjugation (cmConjAtFixedCompletion v h) (valued_cmConjAtFixedCompletion v h)
      (completedCoordinates v e a) = completedCoordinates v e (star a) := by
  have hMap (x : Coeff b) : (completedCoordinates v e x : v.adicCompletion K) =
      algebraMap K (v.adicCompletion K) (coefficientEmbedding e x) := by
    change algebraMap (𝓞 K) (v.adicCompletion K) (e x) = _
    exact IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K) _
  apply Subtype.ext
  change cmConjAtFixedCompletion v h (completedCoordinates v e a : v.adicCompletion K) =
    (completedCoordinates v e (star a) : v.adicCompletion K)
  rw [hMap, hMap, cmConjAtFixedCompletion_above, he]

/-- A norm-minus-one coordinate in the completion with a prescribed residue modulo `q²`. -/
def HasProbeReferenceLift {K : Type} [Field K] [NumberField K] [IsCMField K] {b : ℤ}
    (v : HeightOneSpectrum (𝓞 K)) (h : cPl v = v) (e : Coeff b ≃+* 𝓞 K)
    (q : ℕ) (u₀ : Coeff b) : Prop :=
  let O := v.adicCompletionIntegers K
  let σ : O →+* O :=
    integralConjugation (cmConjAtFixedCompletion v h) (valued_cmConjAtFixedCompletion v h)
  ∃ u : O, σ u * u = -1 ∧ (q : O)^2 ∣ u - completedCoordinates v e u₀

private theorem mapCoordinateCongruence {q : ℕ} [Fact q.Prime] {O : Type} [CommRing O]
    (j : ℤ_[q] →+* O) {a b : ℤ_[q]} (h : (q : ℤ_[q])^2 ∣ a - b) :
    (q : O)^2 ∣ j a - j b := by
  obtain ⟨d, hd⟩ := h
  exact ⟨j d, by simpa only [map_sub, map_pow, map_natCast, map_mul] using congrArg j hd⟩

theorem eisensteinProbe_hasReferenceLift (q : ℕ) (hq : q = 2 ∨ q = 5) :
    HasProbeReferenceLift (eisensteinProbePlace q hq) (eisensteinProbePlace_conjugation q hq)
      eisensteinIntegerCoordinates q (if q = 2 then ⟨1, 2⟩ else ⟨0, 7⟩) := by
  let E := Kstar 3
  let v := eisensteinProbePlace q hq
  let h := eisensteinProbePlace_conjugation q hq
  have hPrime : q.Prime := by rcases hq with rfl | rfl <;> decide
  let p : Nat.Primes := ⟨q, hPrime⟩
  letI : Fact q.Prime := ⟨hPrime⟩
  letI : v.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    principalProbePlace_liesOver (K := E) q hPrime (eisensteinProbeIdeal_prime q hq)
  let O := v.adicCompletionIntegers E
  let σ : O →+* O := integralConjugation (cmConjAtFixedCompletion v h) (valued_cmConjAtFixedCompletion v h)
  let j : ℤ_[q] →+* O := padicBaseIntegersAtPlace v p
  let β : Coeff (-1) →+* O := completedCoordinates v eisensteinIntegerCoordinates
  let z : O := β QuadraticAlgebra.omega
  have hz : z^2 + z + 1 = 0 := by
    have h : (QuadraticAlgebra.omega : Coeff (-1))^2 + QuadraticAlgebra.omega + 1 = 0 := by decide
    simpa only [z, map_add, map_pow, map_one, map_zero] using congrArg β h
  have hσz : σ z = -1 - z := by
    have hc : σ z = β (star (QuadraticAlgebra.omega : Coeff (-1))) :=
      completedCoordinates_conj v h eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj _
    have hw : star (QuadraticAlgebra.omega : Coeff (-1)) = -1 - QuadraticAlgebra.omega := by decide
    rw [hc, hw, map_sub, map_neg, map_one]
  have hj (t : ℤ_[q]) : σ (j t) = j t :=
    Subtype.ext (cmConjAtFixedCompletion_fixesPadicIntegers v h p t)
  unfold HasProbeReferenceLift
  rcases hq with rfl | rfl
  · obtain ⟨t, ht, htClose⟩ := heightRootTwo
    have ht' : (j t)^2 - j t + 2 = 0 := by
      simpa only [map_pow, map_sub, map_add, map_ofNat, map_zero] using congrArg j ht
    have hβ : β ⟨1, 2⟩ = 1 + 2 * z := by
      rw [show (⟨1, 2⟩ : Coeff (-1)) = 1 + 2 * QuadraticAlgebra.omega by decide,
        map_add, map_one, map_mul, map_ofNat]
    refine ⟨1 + j t * z, ?_, ?_⟩
    · change σ (1 + j t * z) * (1 + j t * z) = -1
      simp only [map_add, map_one, map_mul, hj, hσz]
      linear_combination ht' - (j t)^2 * hz
    · change (2 : O)^2 ∣ 1 + j t * z - β ⟨1, 2⟩
      rw [hβ, show 1 + j t * z - (1 + 2 * z) = (j t - 2) * z by ring]
      have hc : (2 : O)^2 ∣ j t - 2 := by
        simpa only [map_ofNat, Nat.cast_ofNat] using mapCoordinateCongruence j htClose
      exact dvd_mul_of_dvd_left hc _
  · obtain ⟨t, ht, htClose⟩ := heightRootFive
    have ht' : (j t)^2 + 1 = 0 := by
      simpa only [map_pow, map_add, map_one, map_zero] using congrArg j ht
    have hβ : β ⟨0, 7⟩ = 7 * z := by
      rw [show (⟨0, 7⟩ : Coeff (-1)) = 7 * QuadraticAlgebra.omega by decide, map_mul, map_ofNat]
    refine ⟨j t * z, ?_, ?_⟩
    · change σ (j t * z) * (j t * z) = -1
      simp only [map_mul, hj, hσz]
      linear_combination ht' - (j t)^2 * hz
    · change (5 : O)^2 ∣ j t * z - β ⟨0, 7⟩
      rw [hβ, show j t * z - 7 * z = (j t - 7) * z by ring]
      have hc : (5 : O)^2 ∣ j t - 7 := by
        simpa only [map_ofNat, Nat.cast_ofNat] using mapCoordinateCongruence j htClose
      exact dvd_mul_of_dvd_left hc _

theorem gaussianProbe_hasReferenceLift :
    HasProbeReferenceLift gaussianProbePlace gaussianProbePlace_conjugation gaussianIntegerCoordinates
      3 ⟨1, 4⟩ := by
  let E := GaussianField
  let v := gaussianProbePlace
  let h := gaussianProbePlace_conjugation
  let p : Nat.Primes := ⟨3, Nat.prime_three⟩
  letI : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩
  letI : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) :=
    principalProbePlace_liesOver (K := E) 3 Nat.prime_three gaussianProbeIdeal_prime
  let O := v.adicCompletionIntegers E
  let σ : O →+* O := integralConjugation (cmConjAtFixedCompletion v h) (valued_cmConjAtFixedCompletion v h)
  let j : ℤ_[3] →+* O := padicBaseIntegersAtPlace v p
  let β : Coeff 0 →+* O := completedCoordinates v gaussianIntegerCoordinates
  let z : O := β QuadraticAlgebra.omega
  have hz : z^2 + 1 = 0 := by
    have h : (QuadraticAlgebra.omega : Coeff 0)^2 + 1 = 0 := by decide
    simpa only [z, map_add, map_pow, map_one, map_zero] using congrArg β h
  have hσz : σ z = -z := by
    have hc : σ z = β (star (QuadraticAlgebra.omega : Coeff 0)) :=
      completedCoordinates_conj v h gaussianIntegerCoordinates gaussianIntegerCoordinates_conj _
    have hw : star (QuadraticAlgebra.omega : Coeff 0) = -QuadraticAlgebra.omega := by decide
    rw [hc, hw, map_neg]
  have hj (t : ℤ_[3]) : σ (j t) = j t :=
    Subtype.ext (cmConjAtFixedCompletion_fixesPadicIntegers v h p t)
  obtain ⟨t, ht, htClose⟩ := heightRootThree
  have ht' : (j t)^2 + 2 = 0 := by
    simpa only [map_pow, map_add, map_ofNat, map_zero] using congrArg j ht
  have hβ : β ⟨1, 4⟩ = 1 + 4 * z := by
    rw [show (⟨1, 4⟩ : Coeff 0) = 1 + 4 * QuadraticAlgebra.omega by decide,
      map_add, map_one, map_mul, map_ofNat]
  refine ⟨1 + j t * z, ?_, ?_⟩
  · change σ (1 + j t * z) * (1 + j t * z) = -1
    simp only [map_add, map_one, map_mul, hj, hσz]
    linear_combination ht' - (j t)^2 * hz
  · change (3 : O)^2 ∣ 1 + j t * z - β ⟨1, 4⟩
    rw [hβ, show 1 + j t * z - (1 + 4 * z) = (j t - 4) * z by ring]
    have hc : (3 : O)^2 ∣ j t - 4 := by
      simpa only [map_ofNat, Nat.cast_ofNat] using mapCoordinateCongruence j htClose
    exact dvd_mul_of_dvd_left hc _

/-- Classify a local numerator image by divisibility by the probe and its square. -/
def completedProbeHeight {O : Type*} [CommRing O] (q : O) (v : Fin 3 → O) : ProbeHeight := by
  classical
  exact if ∀ i, q^2 ∣ v i then .minusOne else if ∀ i, q ∣ v i then .zero else .plusOne

theorem numeratorProbeHeight_in_completion {K : Type} [Field K] [NumberField K] [IsCMField K]
    {b : ℤ} (e : Coeff b ≃+* 𝓞 K) (q : ℕ) (hq : q ≠ 0)
    (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime) (M : Numerator b) (u₀ : Coeff b)
    (u : (principalProbePlace K q hq hp).adicCompletionIntegers K)
    (hLift : (q : (principalProbePlace K q hq hp).adicCompletionIntegers K)^2 ∣
      u - completedCoordinates (principalProbePlace K q hq hp) e u₀) :
    numeratorProbeHeight q M u₀ = completedProbeHeight
      (q : (principalProbePlace K q hq hp).adicCompletionIntegers K)
      (fun i => completedCoordinates (principalProbePlace K q hq hp) e (M i 0) +
        completedCoordinates (principalProbePlace K q hq hp) e (M i 1) * u) := by
  classical
  let v := principalProbePlace K q hq hp
  let O := v.adicCompletionIntegers K
  let β := completedCoordinates v e
  let a : Fin 3 → Coeff b := fun i => M i 0 + M i 1 * u₀
  let y : Fin 3 → O := fun i => β (M i 0) + β (M i 1) * u
  have hPow (k : ℕ) (hk : k ≤ 2) :
      (∀ i, (q : ℤ)^k ∣ (a i).re ∧ (q : ℤ)^k ∣ (a i).im) ↔
        ∀ i, (q : O)^k ∣ y i := by
    refine forall_congr' fun i => ?_
    have hc : ((q : O)^k ∣ β (a i)) ↔
        ((q : ℤ)^k ∣ (a i).re) ∧ ((q : ℤ)^k ∣ (a i).im) :=
      probePower_dvd_iff_coordinates q hq hp e k (a i)
    refine hc.symm.trans ?_
    change (q : O)^k ∣ β (M i 0 + M i 1 * u₀) ↔ (q : O)^k ∣ y i
    rw [map_add, map_mul]
    exact rowDivisibility_of_congruent_coord (q : O) (β (M i 0)) (β (M i 1)) (β u₀) u hLift hk
  have hOne : (∀ i, (q : ℤ) ∣ (a i).re ∧ (q : ℤ) ∣ (a i).im) ↔
      ∀ i, (q : O) ∣ y i := by
    simpa only [pow_one] using hPow 1 (by decide)
  have hTwo := hPow 2 le_rfl
  change (if ∀ i, (q : ℤ)^2 ∣ (a i).re ∧ (q : ℤ)^2 ∣ (a i).im then ProbeHeight.minusOne
    else if ∀ i, (q : ℤ) ∣ (a i).re ∧ (q : ℤ) ∣ (a i).im then ProbeHeight.zero
      else ProbeHeight.plusOne) =
    (if ∀ i, (q : O)^2 ∣ y i then ProbeHeight.minusOne
    else if ∀ i, (q : O) ∣ y i then ProbeHeight.zero else ProbeHeight.plusOne)
  by_cases h₂ : ∀ i, (q : O)^2 ∣ y i
  · rw [if_pos (hTwo.mpr h₂), if_pos h₂]
  · rw [if_neg (fun h => h₂ (hTwo.mp h)), if_neg h₂]
    by_cases h₁ : ∀ i, (q : O) ∣ y i
    · rw [if_pos (hOne.mpr h₁), if_pos h₁]
    · rw [if_neg (fun h => h₁ (hOne.mp h)), if_neg h₁]

#print axioms eisensteinProbe_hasReferenceLift
#print axioms gaussianProbe_hasReferenceLift
#print axioms numeratorProbeHeight_in_completion

end

end K124.UnitaryNeighbors
