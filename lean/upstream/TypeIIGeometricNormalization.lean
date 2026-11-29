import SpectralAlgebra
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace K124

/-- In dimension two, the inverse trace multiplied by the determinant
equals the original trace. -/
theorem inverseTraceTimesDetFinTwo {F : Type*} [Field F] (A : (Matrix (Fin 2) (Fin 2) F)ˣ) :
    (A⁻¹).val.trace * A.val.det = A.val.trace := by
  have hadj : A.val.adjugate = A.val.det • (A⁻¹).val := by
    calc
      _ = A.val.adjugate * (A.val * (A⁻¹).val) := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = _ := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have ht : A.val.adjugate.trace = A.val.trace := by
    rw [Matrix.adjugate_fin_two]
    simp [Matrix.trace, Fin.sum_univ_two, add_comm]
  rw [hadj, Matrix.trace_smul, smul_eq_mul, mul_comm] at ht
  exact ht

/-- Given the local classical Hecke data at geometric Frobenius, recover
the arithmetic squared-Frobenius Type II trace used in the Selmer probe.
The scalar x is q^e and η is the quadratic nebentypus value. -/
theorem typeIITraceFromGeometricNormalization {F : Type*} [Field F]
    (A : (Matrix (Fin 2) (Fin 2) F)ˣ) (x η a : F) (hx : x ≠ 0) (hη : η ^ 2 = 1)
    (htrace : x * (A⁻¹).val.trace = a) (hdet : (A⁻¹).val.det = η) :
    1 + A.val.trace ^ 2 - 2 * A.val.det =
      1 + (a ^ 2 - 2 * η * x ^ 2) / x ^ 2 := by
  have hdetMul : A.val.det * η = 1 := by
    rw [← hdet, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have hd : A.val.det = η := by
    calc
      _ = A.val.det * (η * η) := by rw [← pow_two, hη, mul_one]
      _ = η := by rw [← mul_assoc, hdetMul, one_mul]
  have ht : A.val.trace = (A⁻¹).val.trace * η := by
    rw [← inverseTraceTimesDetFinTwo A, hd]
  have hsq : A.val.trace ^ 2 = (A⁻¹).val.trace ^ 2 := by
    rw [ht, mul_pow, hη, mul_one]
  have hnum : (x * (A⁻¹).val.trace) ^ 2 - 2 * η * x ^ 2 =
      ((A⁻¹).val.trace ^ 2 - 2 * η) * x ^ 2 := by ring
  rw [hd, hsq, ← htrace, hnum, mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]
  ring

#print axioms inverseTraceTimesDetFinTwo
#print axioms typeIITraceFromGeometricNormalization

end K124
