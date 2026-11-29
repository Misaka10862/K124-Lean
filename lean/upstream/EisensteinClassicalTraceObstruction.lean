import EisensteinClassicalDeterminants
import ShiftedHeckeEigenvectors
import TraceCongruence

namespace K124

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F]

omit [IsUltrametricDist F] [CharZero F] in
private theorem normProbePowerLeOne (hCast : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖)
    (q n : ℕ) : ‖(q : F) ^ n‖ ≤ 1 := by
  simpa only [Int.cast_pow, Int.cast_natCast] using
    (hCast ((q : ℤ) ^ n)).trans_le (Padic.norm_int_le_one ((q : ℤ) ^ n))

omit [Fact ℓ.Prime] in
private theorem dvdAbsOfIntDvd {d : ℤ} (h : (ℓ : ℤ) ∣ d) : ℓ ∣ d.natAbs := by
  obtain ⟨k, rfl⟩ := h
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.dvd_mul_right _ _

omit [Fact ℓ.Prime] [IsUltrametricDist F] [CharZero F] in
private theorem castSquareMinusOne (q n : ℕ) :
    ((((q : ℤ) ^ n - 1) ^ 2 : ℤ) : F) = ((q : F) ^ n - 1) ^ 2 := by
  let f := Int.castRingHom F
  change f (((q : ℤ) ^ n - 1) ^ 2) = _
  have hqCast : f (q : ℤ) = (q : F) := by simp [f]
  rw [map_pow, map_sub, map_pow, map_one, hqCast]

private theorem eisensteinTypeIITraceObstruction {n : ℕ}
    (hCast : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖) (q : ℕ) (hq : q ≠ 0)
    (T : Matrix (Fin n) (Fin n) ℤ) (a : F) (v : Fin n → F) (hv : v ≠ 0)
    (he : (T.map fun z => (z : F)).mulVec v = a • v)
    (hTrace : ‖(1 + (a ^ 2 - 2 * (-1 : F) * (q : F) ^ 124) / (q : F) ^ 124) -
      (1 + (q : F) ^ 124 + ((q : F) ^ 124)⁻¹)‖ < 1) :
    ℓ ∣ (T ^ 2 - ((q : ℤ) ^ 124 - 1) ^ 2 • 1).det.natAbs := by
  apply dvdAbsOfIntDvd
  apply determinantDvdOfSmallEigenvalue hCast _ _ v hv
    (shiftedHeckeSquareEigenvector T _ a v he)
  have hx : (q : F) ^ 124 ≠ 0 := pow_ne_zero 124 (Nat.cast_ne_zero.mpr hq)
  have hSmall := typeIIShiftSmall a (-1 : F) ((q : F) ^ 124) hx
    (normProbePowerLeOne hCast q 124) (by norm_num) hTrace
  rw [castSquareMinusOne]
  simpa only [sub_eq_add_neg] using hSmall

private theorem eisensteinAdjointTraceObstruction {n : ℕ}
    (hCast : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖) (q : ℕ) (hq : q ≠ 0)
    (T : Matrix (Fin n) (Fin n) ℤ) (a : F) (v : Fin n → F) (hv : v ≠ 0)
    (he : (T.map fun z => (z : F)).mulVec v = a • v)
    (hTrace : ‖(a ^ 2 / ((-1 : F) * (q : F) ^ 62) - 2) ^ 2 - 1 -
      (1 + ((q : F) ^ 62) ^ 2 + (((q : F) ^ 62)⁻¹) ^ 2)‖ < 1) :
    ℓ ∣ (((T ^ 2 - (-(((q : ℤ) ^ 62 + 1) ^ 2)) • 1).det) *
      (T ^ 2 - ((q : ℤ) ^ 62 - 1) ^ 2 • 1).det).natAbs := by
  have hx : (q : F) ^ 62 ≠ 0 := pow_ne_zero 62 (Nat.cast_ne_zero.mpr hq)
  have hn : ‖(-1 : F) * (q : F) ^ 62‖ ≤ 1 := by
    simpa only [neg_one_mul, norm_neg] using normProbePowerLeOne hCast q 62
  apply dvdAbsOfIntDvd
  rcases adjointShiftEitherSmall a (-1) ((q : F) ^ 62) (by norm_num) hx hn hTrace with hp | hm
  · apply Int.dvd_mul_of_dvd_left
    apply determinantDvdOfSmallEigenvalue hCast _ _ v hv
      (shiftedHeckeSquareEigenvector T _ a v he)
    simpa only [Int.cast_neg, Int.cast_pow, Int.cast_add, Int.cast_natCast,
      Int.cast_one, neg_one_mul] using hp
  · apply Int.dvd_mul_of_dvd_right
    apply determinantDvdOfSmallEigenvalue hCast _ _ v hv
      (shiftedHeckeSquareEigenvector T _ a v he)
    rw [castSquareMinusOne]
    simpa only [neg_one_mul, sub_eq_add_neg] using hm

theorem eisensteinProbe2TypeIISmallTraceDvdC2
    (hCast : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖)
    (a : F) (v : EisensteinProbe2TypeII.I → F) (hv : v ≠ 0)
    (he : (EisensteinProbe2TypeII.T.map fun z => (z : F)).mulVec v = a • v)
    (hTrace : ‖(1 + (a ^ 2 - 2 * (-1 : F) * (2 : F) ^ 124) / (2 : F) ^ 124) -
      (1 + (2 : F) ^ 124 + ((2 : F) ^ 124)⁻¹)‖ < 1) : ℓ ∣ c2 := by
  rw [← eisensteinClassicalC2]
  exact eisensteinTypeIITraceObstruction hCast 2 (by decide) _ a v hv he hTrace

theorem eisensteinProbe5TypeIISmallTraceDvdC5
    (hCast : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖)
    (a : F) (v : EisensteinProbe5TypeII.I → F) (hv : v ≠ 0)
    (he : (EisensteinProbe5TypeII.T.map fun z => (z : F)).mulVec v = a • v)
    (hTrace : ‖(1 + (a ^ 2 - 2 * (-1 : F) * (5 : F) ^ 124) / (5 : F) ^ 124) -
      (1 + (5 : F) ^ 124 + ((5 : F) ^ 124)⁻¹)‖ < 1) : ℓ ∣ c5 := by
  rw [← eisensteinClassicalC5]
  exact eisensteinTypeIITraceObstruction hCast 5 (by decide) _ a v hv he hTrace

theorem eisensteinProbe2AdjointSmallTraceDvdJ2
    (hCast : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖)
    (a : F) (v : EisensteinProbe2AdjointPlus.I → F) (hv : v ≠ 0)
    (he : (EisensteinProbe2AdjointPlus.T.map fun z => (z : F)).mulVec v = a • v)
    (hTrace : ‖(a ^ 2 / ((-1 : F) * (2 : F) ^ 62) - 2) ^ 2 - 1 -
      (1 + ((2 : F) ^ 62) ^ 2 + (((2 : F) ^ 62)⁻¹) ^ 2)‖ < 1) : ℓ ∣ j2 := by
  rw [← eisensteinClassicalJ2]
  exact eisensteinAdjointTraceObstruction hCast 2 (by decide) _ a v hv he hTrace

theorem eisensteinProbe5AdjointSmallTraceDvdJ5
    (hCast : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖)
    (a : F) (v : EisensteinProbe5AdjointPlus.I → F) (hv : v ≠ 0)
    (he : (EisensteinProbe5AdjointPlus.T.map fun z => (z : F)).mulVec v = a • v)
    (hTrace : ‖(a ^ 2 / ((-1 : F) * (5 : F) ^ 62) - 2) ^ 2 - 1 -
      (1 + ((5 : F) ^ 62) ^ 2 + (((5 : F) ^ 62)⁻¹) ^ 2)‖ < 1) : ℓ ∣ j5 := by
  rw [← eisensteinClassicalJ5]
  exact eisensteinAdjointTraceObstruction hCast 5 (by decide) _ a v hv he hTrace

#print axioms eisensteinProbe2TypeIISmallTraceDvdC2
#print axioms eisensteinProbe5TypeIISmallTraceDvdC5
#print axioms eisensteinProbe2AdjointSmallTraceDvdJ2
#print axioms eisensteinProbe5AdjointSmallTraceDvdJ5

end K124
