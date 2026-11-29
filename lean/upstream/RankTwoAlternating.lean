import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace K124

open scoped Matrix

private def alternatingMatrix (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F :=
  fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- The alternating pairing in dimension two has similitude character the determinant. -/
theorem rankTwoAlternatingUnit (F : Type*) [Field F] :
    ∃ J : (Matrix (Fin 2) (Fin 2) F)ˣ, ∀ A : Matrix (Fin 2) (Fin 2) F,
      Aᵀ * J.val * A = A.det • J.val := by
  let J := alternatingMatrix F
  have hRight : J * (-J) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, alternatingMatrix, Matrix.mul_apply]
  have hLeft : (-J) * J = 1 := by
    simpa only [Matrix.neg_mul, Matrix.mul_neg] using hRight
  refine ⟨⟨J, -J, hRight, hLeft⟩, fun A => ?_⟩
  change Aᵀ * J * A = A.det • J
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, alternatingMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul] <;> ring

#print axioms rankTwoAlternatingUnit

end K124
