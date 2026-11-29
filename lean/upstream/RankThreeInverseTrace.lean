import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

set_option maxHeartbeats 2000000

namespace K124

open Polynomial

private theorem compProductOfScaledRoots {F : Type*} [Field F] (c : F) (B : Multiset F) :
    ((B.map fun b => X - C (c * b)).prod).comp (C c * X) =
      C (c ^ B.card) * (B.map fun b => X - C b).prod := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comp, sub_comp,
        X_comp, C_comp]
      rw [ih, pow_succ, C_mul, C_mul]
      ring

private theorem charpolyOfScaledRoots {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (c : F) (hc : c ≠ 0) (A : Matrix n n F) (B : Multiset F)
    (h : (c • A).charpoly = (B.map fun b => X - C (c * b)).prod) :
    A.charpoly = (B.map fun b => X - C b).prod := by
  have hprod : (B.map fun b => X - C (c * b)).prod =
      ((B.map fun b => c * b).map fun b => X - C b).prod := by
    rw [Multiset.map_map]
    rfl
  have hcard : B.card = Fintype.card n := by
    have hd := congrArg natDegree h
    rw [Matrix.charpoly_natDegree_eq_dim, hprod,
      natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map] at hd
    exact hd.symm
  let f := compRingHom (C c * X)
  have hMat : ((c • A).charmatrix.map f) = C c • A.charmatrix := by
    ext i j : 1
    rw [Matrix.map_apply, Matrix.smul_apply]
    change ((c • A).charmatrix i j).comp (C c * X) = C c * A.charmatrix i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, Matrix.smul_apply,
        smul_eq_mul, sub_comp, X_comp, C_comp, C_mul, mul_sub]
    · rw [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hij,
        Matrix.smul_apply, smul_eq_mul, neg_comp, C_comp, C_mul, mul_neg]
  have hScale : (c • A).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * A.charpoly := by
    change f ((c • A).charmatrix.det) = _
    rw [RingHom.map_det]
    change (((c • A).charmatrix.map f).det) = _
    rw [hMat, Matrix.det_smul, map_pow, Matrix.charpoly]
  have hComp := congrArg (fun p : F[X] => p.comp (C c * X)) h
  rw [hScale, compProductOfScaledRoots, hcard] at hComp
  exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ hc)) hComp

private theorem inverseTraceOfSameCharpoly {F n : Type*} [Field F] [Fintype n]
    [DecidableEq n] [Nonempty n] (A D : (Matrix n n F)ˣ)
    (h : A.val.charpoly = D.val.charpoly) : (A⁻¹).val.trace = (D⁻¹).val.trace := by
  have hdet : A.val.det = D.val.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff A.val, Matrix.det_eq_sign_charpoly_coeff D.val, h]
  have hinv : (A.val⁻¹).charpoly = (D.val⁻¹).charpoly := by
    rw [Matrix.charpoly_inv A.val A.isUnit, Matrix.charpoly_inv D.val D.isUnit,
      ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, hdet, h]
  rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff,
    Matrix.coe_units_inv, Matrix.coe_units_inv, hinv]

/-- For reciprocal rank-three roots (z,1,z^{-1}), removing a nonzero
normalizing scale and inverting Frobenius leaves the same trace. -/
theorem rankThreeArithmeticTraceOfScaledReciprocalRoots {F : Type*} [Field F]
    (A : (Matrix (Fin 3) (Fin 3) F)ˣ) (c : F) (hc : c ≠ 0) (z : Fˣ)
    (h : (c • (A⁻¹).val).charpoly =
      (X - C (c * (z : F))) * (X - C c) * (X - C (c * (↑(z⁻¹) : F)))) :
    A.val.trace = (z : F) + 1 + (↑(z⁻¹) : F) := by
  let d : Fin 3 → Fˣ := ![z, 1, z⁻¹]
  let D : (Matrix (Fin 3) (Fin 3) F)ˣ := ⟨
    Matrix.diagonal fun i => (d i : F), Matrix.diagonal fun i => (↑((d i)⁻¹) : F),
    by rw [Matrix.diagonal_mul_diagonal]; simp,
    by rw [Matrix.diagonal_mul_diagonal]; simp⟩
  let B : Multiset F := {(z : F), 1, (↑(z⁻¹) : F)}
  have hScaled : (c • (A⁻¹).val).charpoly = (B.map fun b => X - C (c * b)).prod := by
    rw [h]
    simp [B, mul_assoc]
  have hA := charpolyOfScaledRoots c hc (A⁻¹).val B hScaled
  have hD : D.val.charpoly = (B.map fun b => X - C b).prod := by
    simp [D, d, B, Matrix.charpoly_diagonal, Fin.prod_univ_three, mul_assoc]
  have ht := inverseTraceOfSameCharpoly A⁻¹ D (hA.trans hD.symm)
  rw [inv_inv] at ht
  rw [ht]
  simp [D, d, Matrix.trace_diagonal, Fin.sum_univ_three]
  ac_rfl

#print axioms rankThreeArithmeticTraceOfScaledReciprocalRoots

end K124
