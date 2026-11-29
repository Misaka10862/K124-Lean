import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace K124

/-- A two-dimensional Frobenius trace after squaring. -/
theorem traceSquareFinTwo {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A ^ 2).trace = A.trace ^ 2 - 2 * A.det := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two, pow_two]
  ring

/-- The classical Type II test, with x equal to the scaled cyclotomic eigenvalue. -/
theorem typeIITraceShift {F : Type*} [Field F] (a η x : F)
    (hη : η ^ 2 = 1) (htrace : a ^ 2 - 2 * η * x = 1 + x ^ 2) :
    a ^ 2 - (x + η) ^ 2 = 0 := by
  linear_combination htrace - hη

/-- The two adjoint tests, with x equal to the weight-e cyclotomic eigenvalue. -/
theorem adjointTraceShifts {F : Type*} [Field F] (a η x : F)
    (hη : η ≠ 0) (hx : x ≠ 0)
    (htrace : (a ^ 2 / (η * x) - 2) ^ 2 - 1 = 1 + x ^ 2 + (x⁻¹) ^ 2) :
    a ^ 2 - η * (x + 1) ^ 2 = 0 ∨ a ^ 2 + η * (x - 1) ^ 2 = 0 := by
  have hsquare : (a ^ 2 / (η * x) - 2) ^ 2 = (x + x⁻¹) ^ 2 := by
    calc
      _ = 2 + x ^ 2 + (x⁻¹) ^ 2 := by linear_combination htrace
      _ = _ := by field_simp [hx] <;> ring
  have hηx : η * x ≠ 0 := mul_ne_zero hη hx
  have hproduct : (x + x⁻¹) * (η * x) = η * (x ^ 2 + 1) := by
    field_simp [hx] <;> ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with h | h
  · have hcleared := congrArg (fun v : F => v * (η * x)) h
    rw [sub_mul, div_mul_cancel₀ _ hηx, hproduct] at hcleared
    exact Or.inl (by linear_combination hcleared)
  · have hcleared := congrArg (fun v : F => v * (η * x)) h
    rw [sub_mul, div_mul_cancel₀ _ hηx, neg_mul, hproduct] at hcleared
    exact Or.inr (by linear_combination hcleared)

/-- A target trace in the inert unitary branch gives the actual weight-62 shift. -/
theorem unitaryTraceShift62 {F : Type*} [Field F] (q z A : F) (hq : q ≠ 0)
    (hA : A = q ^ 2 * (z + z⁻¹) + (q - 1))
    (htrace : z + 1 + z⁻¹ = 1 + q ^ 124 + (q ^ 124)⁻¹) :
    q ^ 122 * A = q ^ 248 + (q - 1) * q ^ 122 + 1 := by
  have hz : z + z⁻¹ = q ^ 124 + (q ^ 124)⁻¹ := by linear_combination htrace
  have hpow : q ^ 122 * q ^ 2 = q ^ 124 := by rw [← pow_add]
  calc
    q ^ 122 * A =
        (q ^ 122 * q ^ 2) * (q ^ 124 + (q ^ 124)⁻¹) + (q - 1) * q ^ 122 := by
      rw [hA, hz]
      ring
    _ = _ := by
      rw [hpow, mul_add, mul_inv_cancel₀ (pow_ne_zero _ hq), ← pow_add]
      ring

#print axioms traceSquareFinTwo
#print axioms typeIITraceShift
#print axioms adjointTraceShifts
#print axioms unitaryTraceShift62

end K124
