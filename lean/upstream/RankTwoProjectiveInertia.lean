import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! The two projective centralizer cases for nontrivial quadratic inertia. -/

namespace K124

open Matrix
open scoped Matrix

variable {F : Type*} [Field F] [CharZero F]

private def inertiaInvolution (F : Type*) [Ring F] : Matrix (Fin 2) (Fin 2) F :=
  !![1, 0; 0, -1]

private theorem eq_zero_of_eq_neg {a : F} (h : a = -a) : a = 0 := by
  have h₂ : (2 : F) * a = 0 := by linear_combination h
  exact (mul_eq_zero.mp h₂).resolve_left two_ne_zero

/-- If the Frobenius class centralizes the nontrivial inertia class, its matrix
preserves the two eigenlines or exchanges them. In the exchange case its square
is scalar. The basis is the pair of inertia eigenlines. -/
theorem rankTwoProjectiveInertiaCentralizer (A : Matrix (Fin 2) (Fin 2) F)
    (hA : A.det ≠ 0) (μ : F) (hComm : A * inertiaInvolution F = μ • (inertiaInvolution F * A)) :
    (μ = 1 ∧ A 0 1 = 0 ∧ A 1 0 = 0) ∨
      (μ = -1 ∧ A 0 0 = 0 ∧ A 1 1 = 0 ∧ A * A = (A 0 1 * A 1 0) • 1) := by
  let S := inertiaInvolution F
  have hS : S.det ≠ 0 := by simp [S, inertiaInvolution, Matrix.det_fin_two]
  have hd : A.det * S.det = μ ^ 2 * (A.det * S.det) := by
    simpa only [S, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin,
      mul_comm (inertiaInvolution F).det A.det]
      using congrArg Matrix.det hComm
  have hμ : μ ^ 2 = 1 :=
    mul_right_cancel₀ (mul_ne_zero hA hS) (hd.symm.trans (one_mul _).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hμ.trans (one_pow 2).symm) with hμ₁ | hμ₁
  · refine Or.inl ⟨hμ₁, ?_, ?_⟩
    · apply eq_zero_of_eq_neg
      simpa [hμ₁, inertiaInvolution, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
        (congrFun (congrFun hComm 0) 1).symm
    · apply eq_zero_of_eq_neg
      simpa [hμ₁, inertiaInvolution, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
        congrFun (congrFun hComm 1) 0
  · have h00 : A 0 0 = 0 := by
      apply eq_zero_of_eq_neg
      simpa [hμ₁, inertiaInvolution, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
        congrFun (congrFun hComm 0) 0
    have h11 : A 1 1 = 0 := by
      apply eq_zero_of_eq_neg
      simpa [hμ₁, inertiaInvolution, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
        (congrFun (congrFun hComm 1) 1).symm
    refine Or.inr ⟨hμ₁, h00, h11, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, h00, h11, mul_comm (A 1 0)]

#print axioms rankTwoProjectiveInertiaCentralizer

end K124
