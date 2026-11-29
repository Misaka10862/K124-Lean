import EigenvalueDeterminant
import TraceCongruence
import Mathlib.NumberTheory.Padics.Complex

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace K124

def eisensteinShift62 (q : ℕ) : ℤ :=
  2 * ((q : ℤ) ^ 248 + ((q : ℤ) - 1) * (q : ℤ) ^ 122 + 1)

/-- Exact recovery of the scaled Hecke action in the evaluation basis.
Nonsingularity is needed over characteristic zero. -/
theorem recoveredUnitaryEigenvector {n : ℕ} {F : Type*} [Field F] [CharZero F]
    (E B R : Matrix (Fin n) (Fin n) ℤ) (hEr : E * R = (2 : ℤ) • B)
    (hE : E.det ≠ 0) (a : F) (v : Fin n → F)
    (hB : (B.map fun z => (z : F)).mulVec v =
      a • (E.map fun z => (z : F)).mulVec v) :
    (R.map fun z => (z : F)).mulVec v = ((2 : F) * a) • v := by
  let f := Int.castRingHom F
  let E' := E.map f
  let R' := R.map f
  let B' := B.map f
  change B'.mulVec v = a • E'.mulVec v at hB
  have hdouble : (((2 : ℤ) • B).map f) = (2 : F) • B' := by
    ext i j
    change f ((2 : ℤ) * B i j) = (2 : F) * f (B i j)
    simp [f, map_mul]
  have hmap : E' * R' = (2 : F) • B' := by
    change E.map f * R.map f = _
    rw [← Matrix.map_mul, hEr, hdouble]
  have hEval : E'.mulVec (R'.mulVec v) = E'.mulVec (((2 : F) * a) • v) := by
    calc
      _ = (E' * R').mulVec v := by rw [Matrix.mulVec_mulVec]
      _ = (2 : F) • B'.mulVec v := by rw [hmap, Matrix.smul_mulVec]
      _ = _ := by rw [hB, smul_smul, Matrix.mulVec_smul]
  have hdet : E'.det ≠ 0 := by
    change (E.map fun z => (z : F)).det ≠ 0
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr hE
  have hcancel := congrArg (fun w : Fin n → F => E'.adjugate.mulVec w) hEval
  change E'.adjugate.mulVec (E'.mulVec (R'.mulVec v)) =
    E'.adjugate.mulVec (E'.mulVec (((2 : F) * a) • v)) at hcancel
  have hAdj (x : Fin n → F) : E'.adjugate.mulVec (E'.mulVec x) = E'.det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hAdj, hAdj] at hcancel
  funext i
  exact mul_left_cancel₀ hdet (congrFun hcancel i)

/-- The actual recovered integral operator yields the required prime obstruction
from an admissible unitary trace with norm difference less than one. -/
theorem eisensteinUnitaryDvdOfRecoveredSmallTrace {n ℓ : ℕ} [Fact ℓ.Prime]
    (q : ℕ) (hq : q ≠ 0)
    (E B R : Matrix (Fin n) (Fin n) ℤ) (hEr : E * R = (2 : ℤ) • B)
    (hE : E.det ≠ 0) (a z : PadicAlgCl ℓ) (v : Fin n → PadicAlgCl ℓ) (hv : v ≠ 0)
    (hB : (B.map fun x => (x : PadicAlgCl ℓ)).mulVec v =
      ((q : PadicAlgCl ℓ) ^ 122 * a) • (E.map fun x => (x : PadicAlgCl ℓ)).mulVec v)
    (ha : a = (q : PadicAlgCl ℓ) ^ 2 * (z + z⁻¹) + (q - 1))
    (hTrace : ‖(z + 1 + z⁻¹) -
      (1 + (q : PadicAlgCl ℓ) ^ 124 + ((q : PadicAlgCl ℓ) ^ 124)⁻¹)‖ < 1) :
    (ℓ : ℤ) ∣ (eisensteinShift62 q • (1 : Matrix (Fin n) (Fin n) ℤ) - R).det := by
  let F := PadicAlgCl ℓ
  have hNorm (x : ℤ) : ‖(x : F)‖ = ‖(x : ℚ_[ℓ])‖ := by
    simpa only [map_intCast] using PadicAlgCl.norm_extends ℓ (x : ℚ_[ℓ])
  have hqNorm : ‖(q : F)‖ ≤ 1 := by
    simpa only [Int.cast_natCast] using
      (hNorm (q : ℤ)).trans_le (Padic.norm_int_le_one _)
  have hPowerNorm : ‖(q : F) ^ 124‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hqNorm
  have hu := unitaryShiftSmall62 (q : F) z a (Nat.cast_ne_zero.mpr hq)
    hPowerNorm ha hTrace
  have hR := recoveredUnitaryEigenvector E B R hEr hE ((q : F) ^ 122 * a) v hB
  let s := eisensteinShift62 q
  let A := s • (1 : Matrix (Fin n) (Fin n) ℤ) - R
  let f := Int.castRingHom F
  have hI : (1 : Matrix (Fin n) (Fin n) ℤ).map f = (1 : Matrix (Fin n) (Fin n) F) :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
  have hA : A.map f = (s : F) • (1 : Matrix (Fin n) (Fin n) F) - R.map f := by
    rw [← hI]
    ext i j
    change f (s * ((1 : Matrix (Fin n) (Fin n) ℤ) i j) - R i j) =
      (s : F) * f ((1 : Matrix (Fin n) (Fin n) ℤ) i j) - f (R i j)
    rw [map_sub, map_mul]
    rfl
  have hEig : (A.map fun x => (x : F)).mulVec v =
      ((s : F) - (2 : F) * ((q : F) ^ 122 * a)) • v := by
    change (A.map f).mulVec v = _
    rw [hA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    change (s : F) • v - (R.map fun x => (x : F)).mulVec v = _
    rw [hR, sub_smul]
  have hs : (s : F) =
      2 * ((q : F) ^ 248 + ((q : F) - 1) * (q : F) ^ 122 + 1) := by
    change f (2 * ((q : ℤ) ^ 248 + ((q : ℤ) - 1) * (q : ℤ) ^ 122 + 1)) = _
    have hqCast : f (q : ℤ) = (q : F) := by simp [f]
    have htwoCast : f 2 = (2 : F) := by simp [f]
    simp only [map_mul, map_add, map_sub, map_pow, map_one, hqCast, htwoCast]
  have hTwo : ‖(2 : F)‖ ≤ 1 := by
    simpa only [Int.cast_ofNat] using (hNorm 2).trans_le (Padic.norm_int_le_one _)
  have hSmall : ‖(s : F) - (2 : F) * ((q : F) ^ 122 * a)‖ < 1 := by
    rw [hs, ← mul_sub, norm_mul, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right hTwo (norm_nonneg _)).trans_lt (by simpa using hu)
  exact determinantDvdOfSmallEigenvalue hNorm A _ v hv hEig hSmall

#print axioms recoveredUnitaryEigenvector
#print axioms eisensteinUnitaryDvdOfRecoveredSmallTrace

end K124
