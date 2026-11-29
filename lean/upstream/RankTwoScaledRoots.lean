import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

set_option maxHeartbeats 2000000

namespace K124

open Polynomial

private theorem compScaledLinearFactors {F : Type*} [Field F] (c : F) (B : Multiset F) :
    ((B.map fun b => X - C (c * b)).prod).comp (C c * X) =
      C (c ^ B.card) * (B.map fun b => X - C b).prod := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comp, sub_comp,
        X_comp, C_comp]
      rw [ih, pow_succ, C_mul, C_mul]
      ring

/-- Cancelling a nonzero scale from the roots of a rank-two characteristic polynomial. -/
theorem charpolyFinTwoOfScaledRoots {F : Type*} [Field F] (c : F) (hc : c ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) F) (B : Multiset F)
    (h : (c • A).charpoly = (B.map fun b => X - C (c * b)).prod) :
    A.charpoly = (B.map fun b => X - C b).prod := by
  have hprod : (B.map fun b => X - C (c * b)).prod =
      ((B.map fun b => c * b).map fun b => X - C b).prod := by
    rw [Multiset.map_map]
    rfl
  have hcard : B.card = 2 := by
    have hd := congrArg natDegree h
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hprod,
      natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map] at hd
    exact hd.symm
  have hLeft : (c • A).charpoly.comp (C c * X) = C (c ^ 2) * A.charpoly := by
    simp only [Matrix.charpoly_fin_two, Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin,
      smul_eq_mul, add_comp, sub_comp, mul_comp, pow_comp, X_comp, C_comp, C_mul, map_pow]
    ring
  have hcomp := congrArg (fun P : F[X] => P.comp (C c * X)) h
  rw [hLeft, compScaledLinearFactors, hcard] at hcomp
  exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 hc)) hcomp

#print axioms charpolyFinTwoOfScaledRoots

end K124
