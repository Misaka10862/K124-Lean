import ActualRankThreeSkew
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# The rank-three upper-unipotent coordinates in the antidiagonal Witt frame

This file proves the field algebra used by the actual `borelU` adapter.
The inverse of two occurs only in the field.  No integral or odd-residue
assumption is made here.
-/

noncomputable section
open Matrix
open scoped Matrix

namespace K124.UnitaryNeighbors.RankThreeHaar

variable {L : Type*} [Field L]

theorem sigma_squared (σ : L →+* L) (hσ : Function.Involutive σ) (x : L) :
    σ (σ x) = x := hσ x

def unipotentMatrix (σ : L →+* L) (x y : L) : Matrix (Fin 3) (Fin 3) L :=
  !![1, x, y; 0, 1, -σ x; 0, 0, 1]

theorem unipotentMatrix_mul (σ : L →+* L) (x y x' y' : L) :
    unipotentMatrix σ x y * unipotentMatrix σ x' y' =
      unipotentMatrix σ (x + x') (y + y' - x * σ x') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipotentMatrix, Matrix.mul_apply, Fin.sum_univ_succ, map_add] <;> ring

@[simp] theorem unipotentMatrix_zero (σ : L →+* L) :
    unipotentMatrix σ 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentMatrix]

def unipotentGL (σ : L →+* L) (x y : L) : GL (Fin 3) L where
  val := unipotentMatrix σ x y
  inv := unipotentMatrix σ (-x) (-y - x * σ x)
  val_inv := by
    rw [unipotentMatrix_mul]
    have h : y + (-y - x * σ x) - x * σ (-x) = 0 := by rw [map_neg]; ring
    rw [add_neg_cancel, h, unipotentMatrix_zero]
  inv_val := by
    rw [unipotentMatrix_mul]
    have h : (-y - x * σ x) + y - (-x) * σ x = 0 := by ring
    rw [neg_add_cancel, h, unipotentMatrix_zero]

@[simp] theorem unipotentGL_val (σ : L →+* L) (x y : L) :
    (unipotentGL σ x y).val = unipotentMatrix σ x y := rfl

@[simp] theorem unipotentGL_inv_val (σ : L →+* L) (x y : L) :
    ((unipotentGL σ x y)⁻¹).val =
      unipotentMatrix σ (-x) (-y - x * σ x) := rfl

section Centered

variable [CharZero L]

def centeredY (σ : L →+* L) (x : L) (t : skew σ) : L :=
  (t : L) - x * σ x / 2

theorem centeredY_trace (σ : L →+* L) (hσ : Function.Involutive σ)
    (x : L) (t : skew σ) :
    centeredY σ x t + σ (centeredY σ x t) = -x * σ x := by
  simp only [centeredY, map_sub, map_div₀, map_mul, map_ofNat,
    sigma_coe_skew, sigma_squared σ hσ]
  ring

theorem centered_skew (σ : L →+* L) (hσ : Function.Involutive σ)
    (x y : L) (hy : y + σ y = -x * σ x) :
    σ (y + x * σ x / 2) = -(y + x * σ x / 2) := by
  simp only [map_add, map_div₀, map_mul, map_ofNat, sigma_squared σ hσ]
  linear_combination hy

/-- The shear term is itself in the same anti-invariant line. -/
def shear (σ : L →+* L) (hσ : Function.Involutive σ) (x x' : L) : skew σ :=
  ⟨(x' * σ x - x * σ x') / 2, by
    simp only [mem_skew, map_div₀, map_sub, map_mul, map_ofNat, sigma_squared σ hσ]
    ring⟩

@[simp] theorem shear_coe (σ : L →+* L) (hσ : Function.Involutive σ)
    (x x' : L) : (shear σ hσ x x' : L) = (x' * σ x - x * σ x') / 2 := rfl

theorem centeredY_mul (σ : L →+* L) (hσ : Function.Involutive σ)
    (x x' : L) (t t' : skew σ) :
    centeredY σ x t + centeredY σ x' t' - x * σ x' =
      centeredY σ (x + x') (t + t' + shear σ hσ x x') := by
  simp only [centeredY, AddSubgroup.coe_add, shear_coe, map_add]
  ring

theorem centeredMatrix_mul (σ : L →+* L) (hσ : Function.Involutive σ)
    (x x' : L) (t t' : skew σ) :
    unipotentMatrix σ x (centeredY σ x t) *
        unipotentMatrix σ x' (centeredY σ x' t') =
      unipotentMatrix σ (x + x')
        (centeredY σ (x + x') (t + t' + shear σ hσ x x')) := by
  rw [unipotentMatrix_mul, centeredY_mul]

/-- The field calculation retains the norm-one hypothesis on the middle
coordinate.  It does not reinterpret the middle coordinate as trivial. -/
theorem firstScale_norm (σ : L →+* L) (a b : Lˣ)
    (hb : (b : L) * σ (b : L) = 1) (x : L) :
    (((a : L) / (b : L)) * x) * σ (((a : L) / (b : L)) * x) =
      ((a : L) * σ (a : L)) * (x * σ x) := by
  simp only [map_mul, map_div₀]
  calc
    (((a : L) / (b : L)) * x) * ((σ (a : L) / σ (b : L)) * σ x) =
        (((a : L) * σ (a : L)) / ((b : L) * σ (b : L))) * (x * σ x) := by
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    _ = ((a : L) * σ (a : L)) * (x * σ x) := by rw [hb, div_one]

theorem centeredY_normScale (σ : L →+* L) [TopologicalSpace L]
    [IsTopologicalRing L] (hσ : Function.Involutive σ)
    (a b : Lˣ) (hb : (b : L) * σ (b : L) = 1)
    (x : L) (t : skew σ) :
    centeredY σ (((a : L) / (b : L)) * x) (normScale σ hσ a t) =
      ((a : L) * σ (a : L)) * centeredY σ x t := by
  rw [centeredY, coe_normScale, firstScale_norm σ a b hb]
  unfold centeredY
  ring

end Centered

#print axioms unipotentMatrix_mul
#print axioms centeredY_trace
#print axioms centered_skew
#print axioms centeredMatrix_mul
#print axioms firstScale_norm
#print axioms centeredY_normScale

end K124.UnitaryNeighbors.RankThreeHaar
