import PrincipalUnitNormKernel
import UnitaryProbeReferenceLifts

/-! Norm surjectivity on depth-two principal units for the dyadic unramified quadratic field. -/

namespace K124.UnitaryNeighbors

open Formalism.UG NumberField IsDedekindDomain HeightOneSpectrum UpperTheory.V UpperTheory.V.Af.Bc

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open private liftMonicQuadraticAtSquare from PadicProbeHeightLifts
open private completedCoordinates completedCoordinates_conj from UnitaryProbeReferenceLifts

variable [Fact (2 : ℕ).Prime]

/-- A value congruent to one modulo four has a lift congruent to one modulo
four under the Eisenstein norm form. -/
theorem dyadicNormEquation_at_four (s : ℤ_[2]) (hs : (2 : ℤ_[2])^2 ∣ s - 1) :
    ∃ a : ℤ_[2], a^2 - a + (1 - s) = 0 ∧ (2 : ℤ_[2])^2 ∣ a := by
  have hAt : (2 : ℤ_[2])^2 ∣ 0^2 + (-1) * 0 + (1 - s) := by
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add]
    rw [← neg_sub, dvd_neg]
    exact hs
  have hd : ¬ (2 : ℤ_[2]) ∣ 2 * 0 + (-1) := by
    intro h
    have hv := (PadicInt.norm_lt_one_iff_dvd _).2 h
    simpa using hv
  obtain ⟨a, ha, hClose⟩ := liftMonicQuadraticAtSquare 0 (-1) (1 - s) hAt hd
  exact ⟨a, by simpa [sub_eq_add_neg] using ha, by simpa using hClose⟩

/-- The actual Eisenstein completion above two realizes every depth-two
principal norm in the embedded base integers at the same depth. -/
theorem eisensteinDyadicNorm_at_four (s : ℤ_[2]) (hs : (2 : ℤ_[2])^2 ∣ s - 1) :
    let E := Kstar 3
    let v := eisensteinProbePlace 2 (Or.inl rfl)
    let h := eisensteinProbePlace_conjugation 2 (Or.inl rfl)
    letI : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
      principalProbePlace_liesOver (K := E) 2 Nat.prime_two (eisensteinProbeIdeal_prime 2 (Or.inl rfl))
    let j := padicBaseIntegersAtPlace v ⟨2, Nat.prime_two⟩
    let O := v.adicCompletionIntegers E
    let σ : O →+* O := integralConjugation (cmConjAtFixedCompletion v h) (valued_cmConjAtFixedCompletion v h)
    ∃ u : O, (2 : O)^2 ∣ u - 1 ∧ u * σ u = j s := by
  dsimp only
  let E := Kstar 3
  let v := eisensteinProbePlace 2 (Or.inl rfl)
  let h := eisensteinProbePlace_conjugation 2 (Or.inl rfl)
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  letI : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
    principalProbePlace_liesOver (K := E) 2 Nat.prime_two (eisensteinProbeIdeal_prime 2 (Or.inl rfl))
  let O := v.adicCompletionIntegers E
  let j : ℤ_[2] →+* O := padicBaseIntegersAtPlace v p
  let σ : O →+* O := integralConjugation (cmConjAtFixedCompletion v h) (valued_cmConjAtFixedCompletion v h)
  let β : Coeff (-1) →+* O := completedCoordinates v eisensteinIntegerCoordinates
  let z := β QuadraticAlgebra.omega
  have hZ : z^2 + z + 1 = 0 := by
    have h : (QuadraticAlgebra.omega : Coeff (-1))^2 + QuadraticAlgebra.omega + 1 = 0 := by decide
    simpa only [z, map_add, map_pow, map_one, map_zero] using congrArg β h
  have hσz : σ z = -1 - z := by
    have hc : σ z = β (star (QuadraticAlgebra.omega : Coeff (-1))) :=
      completedCoordinates_conj v h eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj _
    rw [hc, show star (QuadraticAlgebra.omega : Coeff (-1)) = -1 - QuadraticAlgebra.omega by decide,
      map_sub, map_neg, map_one]
  have hFix (t : ℤ_[2]) : σ (j t) = j t :=
    Subtype.ext (cmConjAtFixedCompletion_fixesPadicIntegers v h p t)
  obtain ⟨a, ha, hClose⟩ := dyadicNormEquation_at_four s hs
  have ha' : (j a)^2 - j a + (1 - j s) = 0 := by
    simpa only [map_add, map_sub, map_pow, map_one, map_zero] using congrArg j ha
  change ∃ u : O, (2 : O)^2 ∣ u - 1 ∧ u * σ u = j s
  refine ⟨1 + j a * z, ?_, ?_⟩
  · rw [add_comm 1, add_sub_cancel_right]
    have hJ : (2 : O)^2 ∣ j a := by simpa only [map_pow, map_ofNat] using map_dvd j hClose
    exact dvd_mul_of_dvd_left hJ _
  · simp only [map_add, map_mul, map_one, hFix, hσz]
    linear_combination ha' - (j a)^2 * hZ

#print axioms dyadicNormEquation_at_four
#print axioms eisensteinDyadicNorm_at_four

end

end K124.UnitaryNeighbors
