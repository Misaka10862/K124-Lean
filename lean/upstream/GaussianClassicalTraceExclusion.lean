import ShiftedHeckeEigenvectors
import TraceCongruence
import GaussianC4HeckeCertificate
import GaussianC8HeckeCertificate
import GaussianJplusHeckeCertificate
import GaussianJminusHeckeCertificate

namespace K124

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F]

omit [IsUltrametricDist F] [CharZero F] in
private theorem normThreePowerLeOne (hcastNorm : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖)
    (n : ℕ) : ‖(3 : F) ^ n‖ ≤ 1 := by
  simpa only [Int.cast_pow, Int.cast_ofNat] using
    (hcastNorm ((3 : ℤ) ^ n)).trans_le (Padic.norm_int_le_one ((3 : ℤ) ^ n))

private theorem typeIITraceLowerBound {n : ℕ}
    (hcastNorm : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖)
    (η a : F) (hη : η ^ 2 = 1) (T : Matrix (Fin n) (Fin n) ℤ) (s : ℤ)
    (hs : (s : F) = ((3 : F) ^ 124 + η) ^ 2)
    (v : Fin n → F) (hv : v ≠ 0) (he : (T.map fun z => (z : F)).mulVec v = a • v)
    (hNotDvd : ¬ (ℓ : ℤ) ∣ (T ^ 2 - s • 1).det) :
    1 ≤ ‖(1 + (a ^ 2 - 2 * η * (3 : F) ^ 124) / (3 : F) ^ 124) -
      (1 + (3 : F) ^ 124 + ((3 : F) ^ 124)⁻¹)‖ := by
  have hnorm := shiftedHeckeEigenvalueNormLowerBound hcastNorm T s a v hv he hNotDvd
  rw [hs] at hnorm
  by_contra hc
  have h3 : (3 : F) ^ 124 ≠ 0 := pow_ne_zero 124 (by norm_num)
  exact (not_lt_of_ge hnorm) (typeIIShiftSmall a η ((3 : F) ^ 124) h3
    (normThreePowerLeOne hcastNorm 124) hη (lt_of_not_ge hc))

/-- The actual level-eight χ₋₄ matrix excludes the Type II small trace. -/
theorem gaussianTypeIIFourTraceLowerBound
    (hcastNorm : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖)
    (hH : ℓ ∣ candidate) (a : F) (v : GaussianC4HeckeCertificate.I → F)
    (hv : v ≠ 0)
    (he : (GaussianC4HeckeCertificate.heckeMatrix.map fun z => (z : F)).mulVec v = a • v) :
    1 ≤ ‖(1 + (a ^ 2 - 2 * (-1 : F) * (3 : F) ^ 124) / (3 : F) ^ 124) -
      (1 + (3 : F) ^ 124 + ((3 : F) ^ 124)⁻¹)‖ := by
  apply typeIITraceLowerBound hcastNorm (-1) a (by norm_num)
    GaussianC4HeckeCertificate.heckeMatrix GaussianC4HeckeCertificate.shift _ v hv he
    (GaussianC4HeckeCertificate.determinantPrimeToCandidateDivisor hH)
  let f := Int.castRingHom F
  change f (((3 : ℤ) ^ 124 - 1) ^ 2) = ((3 : F) ^ 124 + -1) ^ 2
  have hf : f (3 : ℤ) = (3 : F) := by simp [f]
  rw [map_pow, map_sub, map_pow, map_one, hf, sub_eq_add_neg]

/-- The actual level-eight χ₋₈ matrix excludes the other Type II small trace. -/
theorem gaussianTypeIIEightTraceLowerBound
    (hcastNorm : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖)
    (hH : ℓ ∣ candidate) (a : F) (v : GaussianC8HeckeCertificate.I → F)
    (hv : v ≠ 0)
    (he : (GaussianC8HeckeCertificate.heckeMatrix.map fun z => (z : F)).mulVec v = a • v) :
    1 ≤ ‖(1 + (a ^ 2 - 2 * (1 : F) * (3 : F) ^ 124) / (3 : F) ^ 124) -
      (1 + (3 : F) ^ 124 + ((3 : F) ^ 124)⁻¹)‖ := by
  apply typeIITraceLowerBound hcastNorm 1 a (by norm_num)
    GaussianC8HeckeCertificate.heckeMatrix GaussianC8HeckeCertificate.shift _ v hv he
    (GaussianC8HeckeCertificate.determinantPrimeToCandidateDivisor hH)
  simp only [GaussianC8HeckeCertificate.shift, Int.cast_pow, Int.cast_add,
    Int.cast_ofNat, Int.cast_one]

private theorem adjointMatricesAgree :
    GaussianJminusHeckeCertificate.heckeMatrix = GaussianJplusHeckeCertificate.heckeMatrix := rfl

/-- Either small adjoint shift contradicts one of the two actual level-16
matrix certificates for the same Hecke eigenvector. -/
theorem gaussianAdjointTraceLowerBound
    (hcastNorm : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖)
    (hH : ℓ ∣ candidate) (a : F) (v : GaussianJplusHeckeCertificate.I → F)
    (hv : v ≠ 0)
    (he : (GaussianJplusHeckeCertificate.heckeMatrix.map fun z => (z : F)).mulVec v = a • v) :
    1 ≤ ‖((a ^ 2 / ((-1 : F) * (3 : F) ^ 62) - 2) ^ 2 - 1) -
      (1 + ((3 : F) ^ 62) ^ 2 + (((3 : F) ^ 62)⁻¹) ^ 2)‖ := by
  by_contra h
  have hx : (3 : F) ^ 62 ≠ 0 := pow_ne_zero 62 (by norm_num)
  have hn : ‖(-1 : F) * (3 : F) ^ 62‖ ≤ 1 := by
    simpa only [neg_one_mul, norm_neg] using normThreePowerLeOne hcastNorm 62
  rcases adjointShiftEitherSmall a (-1) ((3 : F) ^ 62) (by norm_num) hx hn
      (lt_of_not_ge h) with hp | hm
  · have hUnit := shiftedHeckeEigenvalueNormLowerBound hcastNorm
      GaussianJplusHeckeCertificate.heckeMatrix GaussianJplusHeckeCertificate.shift a v hv he
      (GaussianJplusHeckeCertificate.determinantPrimeToCandidateDivisor hH)
    have hs : (GaussianJplusHeckeCertificate.shift : F) = -(((3 : F) ^ 62 + 1) ^ 2) := by
      simp only [GaussianJplusHeckeCertificate.shift, Int.cast_neg, Int.cast_pow,
        Int.cast_add, Int.cast_ofNat, Int.cast_one]
    rw [hs] at hUnit
    exact (not_lt_of_ge hUnit) (by simpa only [neg_one_mul] using hp)
  · have he' : (GaussianJminusHeckeCertificate.heckeMatrix.map fun z => (z : F)).mulVec v =
        a • v := by rwa [adjointMatricesAgree]
    have hUnit := shiftedHeckeEigenvalueNormLowerBound hcastNorm
      GaussianJminusHeckeCertificate.heckeMatrix GaussianJminusHeckeCertificate.shift a v hv he'
      (GaussianJminusHeckeCertificate.determinantPrimeToCandidateDivisor hH)
    have hs : (GaussianJminusHeckeCertificate.shift : F) = ((3 : F) ^ 62 - 1) ^ 2 := by
      simp only [GaussianJminusHeckeCertificate.shift, Int.cast_pow, Int.cast_sub,
        Int.cast_ofNat, Int.cast_one]
    rw [hs] at hUnit
    exact (not_lt_of_ge hUnit) (by simpa only [neg_one_mul, sub_eq_add_neg] using hm)

#print axioms gaussianTypeIIFourTraceLowerBound
#print axioms gaussianTypeIIEightTraceLowerBound
#print axioms gaussianAdjointTraceLowerBound

end K124
