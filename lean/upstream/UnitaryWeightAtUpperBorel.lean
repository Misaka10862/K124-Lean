import UnitaryPolynomialHighestWeight
import Mathlib.LinearAlgebra.Matrix.Block

/-! Specify the weight character on the actual upper triangular group. -/

namespace K124.UnitaryPolynomial

open Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open private leftArgument from UnitaryPolynomialHighestWeight

/-- The highest-weight vector transforms by the first diagonal coordinate
to the indicated power and the reciprocal third coordinate to the same power. -/
theorem glThreeWeightVector_upperTriangular (m : ℕ) (g : GL (Fin 3) ℂ)
    (hg : g.val.IsUpperTriangular) :
    glThreePolynomialQuotient m g (glThreeWeightVector m) =
      ((g.val 0 0 * (g.val 2 2)⁻¹) ^ (m + 1)) • glThreeWeightVector m := by
  have hMul : leftArgument g * g.val = 1 := by
    change (g⁻¹).val * g.val = _
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hMul' : g.val * leftArgument g = 1 := by
    change g.val * (g⁻¹).val = _
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  letI : Invertible g.val := ⟨leftArgument g, hMul, hMul'⟩
  have hLeft : leftArgument g = g.val⁻¹ := (Matrix.inv_eq_left_inv hMul).symm
  have hInv : (leftArgument g).IsUpperTriangular := by
    rw [hLeft]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg
  have hi₀ : leftArgument g 2 0 = 0 := hInv (by decide : (0 : Fin 3) < 2)
  have hi₁ : leftArgument g 2 1 = 0 := hInv (by decide : (1 : Fin 3) < 2)
  have hProd : leftArgument g 2 2 * g.val 2 2 = 1 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) hMul
    simpa only [Matrix.mul_apply, Fin.sum_univ_three, hi₀, hi₁, zero_mul, zero_add,
      Matrix.one_apply_eq] using h
  have hDiag : g.val 2 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hProd
    exact zero_ne_one hProd
  have hI : leftArgument g 2 2 = (g.val 2 2)⁻¹ := by
    calc
      _ = leftArgument g 2 2 * (g.val 2 2 * (g.val 2 2)⁻¹) := by
        rw [mul_inv_cancel₀ hDiag, mul_one]
      _ = _ := by rw [← mul_assoc, hProd, one_mul]
  rw [glThreeWeightVector_upper m g hi₀ hi₁ (hg (by decide : (0 : Fin 3) < 1))
    (hg (by decide : (0 : Fin 3) < 2)), hI, mul_comm (g.val 2 2)⁻¹]

/-- In the project bidegree, the character is `t₁^61 t₃^(-61)`. -/
theorem glThreeWeightVector_weight61 (g : GL (Fin 3) ℂ) (hg : g.val.IsUpperTriangular) :
    glThreePolynomialQuotient 60 g (glThreeWeightVector 60) =
      ((g.val 0 0) ^ 61 * ((g.val 2 2)⁻¹) ^ 61) • glThreeWeightVector 60 := by
  simpa only [Nat.reduceAdd, mul_pow] using glThreeWeightVector_upperTriangular 60 g hg

#print axioms glThreeWeightVector_upperTriangular
#print axioms glThreeWeightVector_weight61

end

end K124.UnitaryPolynomial
