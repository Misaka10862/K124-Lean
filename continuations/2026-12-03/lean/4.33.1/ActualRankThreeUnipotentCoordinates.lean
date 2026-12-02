import ActualRankThreeUnipotentAlgebra
import Development.AbelianVarietyTheory.Definitions.Divisors.LineOppositeParabolicUnitaryLeviSectionEq

/-!
# Coordinates on the original rank-three unitary unipotent radical

The target of the coordinate map is literally `(GlobalTheory.LGrp.borelU
σ 3).U`.  The defining Gram matrix is the original `antiJ L 3`.
This is the adapter used in the original Haar-modulus calculation.
-/

noncomputable section
open Matrix Formalism.UG GlobalTheory.LGrp
open scoped Matrix

namespace K124.UnitaryNeighbors.RankThreeHaar

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

/-- An actual unitary matrix in the original antidiagonal Witt frame. -/
def unipotentUnitary (σ : L →+* L) (hσ : Function.Involutive σ)
    (x y : L) (hy : y + σ y = -x * σ x) : GU σ 3 :=
  ⟨unipotentGL σ x y, by
    apply (mem_GU_iff σ 3 _).2
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [unipotentGL, unipotentMatrix, sigma_squared σ hσ] <;> linear_combination -hy⟩

@[simp] theorem unipotentUnitary_val (σ : L →+* L) (hσ : Function.Involutive σ)
    (x y : L) (hy : y + σ y = -x * σ x) :
    (unipotentUnitary σ hσ x y hy).val.val = unipotentMatrix σ x y := rfl

theorem unipotentUnitary_mem (σ : L →+* L) (hσ : Function.Involutive σ)
    (x y : L) (hy : y + σ y = -x * σ x) :
    unipotentUnitary σ hσ x y hy ∈ (borelU σ 3).U := by
  apply (mem_borelU_U σ 3 _).2
  constructor
  · intro i j hji
    fin_cases i <;> fin_cases j <;>
      simp_all [unipotentUnitary, unipotentGL, unipotentMatrix]
  · intro i
    fin_cases i <;> rfl

def unipotentRadical (σ : L →+* L) (hσ : Function.Involutive σ)
    (x y : L) (hy : y + σ y = -x * σ x) : (borelU σ 3).U :=
  ⟨unipotentUnitary σ hσ x y hy, unipotentUnitary_mem σ hσ x y hy⟩

def radicalMatrix (σ : L →+* L) (u : (borelU σ 3).U) :
    Matrix (Fin 3) (Fin 3) L := u.val.val.val

theorem radicalMatrix_shape (σ : L →+* L) (u : (borelU σ 3).U) :
    radicalMatrix σ u =
      !![1, radicalMatrix σ u 0 1, radicalMatrix σ u 0 2;
         0, 1, radicalMatrix σ u 1 2; 0, 0, 1] := by
  obtain ⟨hu, hd⟩ := (mem_borelU_U σ 3 u.val).1 u.property
  have h10 : radicalMatrix σ u 1 0 = 0 := hu 1 0 (by decide)
  have h20 : radicalMatrix σ u 2 0 = 0 := hu 2 0 (by decide)
  have h21 : radicalMatrix σ u 2 1 = 0 := hu 2 1 (by decide)
  have h00 : radicalMatrix σ u 0 0 = 1 := hd 0
  have h11 : radicalMatrix σ u 1 1 = 1 := hd 1
  have h22 : radicalMatrix σ u 2 2 = 1 := hd 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h20, h21, h00, h11, h22]

/-- The unitary equation forces the third off-diagonal entry; it is not
an extra condition on an independently introduced coordinate group. -/
theorem radicalMatrix_12 (σ : L →+* L) (u : (borelU σ 3).U) :
    radicalMatrix σ u 1 2 = -σ (radicalMatrix σ u 0 1) := by
  have hu : cT σ (radicalMatrix σ u) * antiJ L 3 * radicalMatrix σ u = antiJ L 3 :=
    u.val.property
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) L => M 1 2) hu
  rw [radicalMatrix_shape σ u] at h
  simp [cT, antiJ, Matrix.mul_apply, Fin.sum_univ_succ] at h
  linear_combination h

theorem radicalMatrix_trace (σ : L →+* L) (hσ : Function.Involutive σ)
    (u : (borelU σ 3).U) :
    radicalMatrix σ u 0 2 + σ (radicalMatrix σ u 0 2) =
      -radicalMatrix σ u 0 1 * σ (radicalMatrix σ u 0 1) := by
  have hu : cT σ (radicalMatrix σ u) * antiJ L 3 * radicalMatrix σ u = antiJ L 3 :=
    u.val.property
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) L => M 2 2) hu
  rw [radicalMatrix_shape σ u] at h
  simp [cT, antiJ, Matrix.mul_apply, Fin.sum_univ_succ,
    radicalMatrix_12, sigma_squared σ hσ] at h
  linear_combination h

theorem radicalMatrix_eq_unipotentMatrix (σ : L →+* L)
    (u : (borelU σ 3).U) :
    radicalMatrix σ u =
      unipotentMatrix σ (radicalMatrix σ u 0 1) (radicalMatrix σ u 0 2) := by
  rw [radicalMatrix_shape σ u, radicalMatrix_12]
  rfl

variable [CharZero L]

def centeredUnipotent (σ : L →+* L) (hσ : Function.Involutive σ)
    (x : L) (t : skew σ) : (borelU σ 3).U :=
  unipotentRadical σ hσ x (centeredY σ x t) (centeredY_trace σ hσ x t)

@[simp] theorem centeredUnipotent_matrix (σ : L →+* L)
    (hσ : Function.Involutive σ) (x : L) (t : skew σ) :
    radicalMatrix σ (centeredUnipotent σ hσ x t) =
      unipotentMatrix σ x (centeredY σ x t) := rfl

@[simp] theorem centeredUnipotent_01 (σ : L →+* L)
    (hσ : Function.Involutive σ) (x : L) (t : skew σ) :
    radicalMatrix σ (centeredUnipotent σ hσ x t) 0 1 = x := rfl

@[simp] theorem centeredUnipotent_02 (σ : L →+* L)
    (hσ : Function.Involutive σ) (x : L) (t : skew σ) :
    radicalMatrix σ (centeredUnipotent σ hσ x t) 0 2 = centeredY σ x t := rfl

def centeredCoordinate (σ : L →+* L) (hσ : Function.Involutive σ)
    (u : (borelU σ 3).U) : skew σ :=
  ⟨radicalMatrix σ u 0 2 +
    radicalMatrix σ u 0 1 * σ (radicalMatrix σ u 0 1) / 2,
    centered_skew σ hσ _ _ (radicalMatrix_trace σ hσ u)⟩

def unipotentCoordinateEquiv (σ : L →+* L) (hσ : Function.Involutive σ) :
    (L × skew σ) ≃ (borelU σ 3).U where
  toFun p := centeredUnipotent σ hσ p.1 p.2
  invFun u := (radicalMatrix σ u 0 1, centeredCoordinate σ hσ u)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change centeredY σ p.1 p.2 + p.1 * σ p.1 / 2 = (p.2 : L)
      simp [centeredY]
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    change unipotentMatrix σ (radicalMatrix σ u 0 1)
      (centeredY σ (radicalMatrix σ u 0 1) (centeredCoordinate σ hσ u)) =
      radicalMatrix σ u
    have hy : centeredY σ (radicalMatrix σ u 0 1) (centeredCoordinate σ hσ u) =
        radicalMatrix σ u 0 2 := by simp [centeredY, centeredCoordinate]
    rw [hy, ← radicalMatrix_eq_unipotentMatrix]

theorem centeredUnipotent_mul (σ : L →+* L) (hσ : Function.Involutive σ)
    (x x' : L) (t t' : skew σ) :
    centeredUnipotent σ hσ x t * centeredUnipotent σ hσ x' t' =
      centeredUnipotent σ hσ (x + x') (t + t' + shear σ hσ x x') := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  exact centeredMatrix_mul σ hσ x x' t t'

theorem continuous_unipotentCoordinates (σ : L →+* L)
    (hσ : Function.Involutive σ) (hσc : Continuous σ) :
    Continuous (unipotentCoordinateEquiv σ hσ) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Units.continuous_iff.2
  constructor
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [unipotentCoordinateEquiv, centeredUnipotent, unipotentRadical,
        unipotentUnitary, unipotentGL, unipotentMatrix, centeredY,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> fun_prop
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [unipotentCoordinateEquiv, centeredUnipotent, unipotentRadical,
        unipotentUnitary, unipotentGL, unipotentMatrix, centeredY,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> fun_prop

theorem continuous_unipotentCoordinates_symm (σ : L →+* L)
    (hσ : Function.Involutive σ) (hσc : Continuous σ) :
    Continuous (unipotentCoordinateEquiv σ hσ).symm := by
  have hm (i j : Fin 3) : Continuous (fun u : (borelU σ 3).U => radicalMatrix σ u i j) :=
    (continuous_entry i j).comp (continuous_subtype_val.comp continuous_subtype_val)
  exact (hm 0 1).prodMk
    (((hm 0 2).add (((hm 0 1).mul (hσc.comp (hm 0 1))).div_const 2)).subtype_mk _)

/-- Actual coordinates, including the original subspace topology. -/
def unipotentCoordinates (σ : L →+* L) (hσ : Function.Involutive σ)
    (hσc : Continuous σ) : (L × skew σ) ≃ₜ (borelU σ 3).U where
  toEquiv := unipotentCoordinateEquiv σ hσ
  continuous_toFun := continuous_unipotentCoordinates σ hσ hσc
  continuous_invFun := continuous_unipotentCoordinates_symm σ hσ hσc

theorem continuous_shear_right (σ : L →+* L) (hσ : Function.Involutive σ)
    (hσc : Continuous σ) (x' : L) : Continuous (shear σ hσ · x') :=
  ((continuous_const.mul hσc).sub (continuous_id.mul continuous_const)).div_const 2 |>.subtype_mk _

/-- Right translation is translation plus a continuous shear in the
actual chart.  This is the exact hypothesis of the pinned product-Haar API. -/
theorem unipotentCoordinates_right_translation (σ : L →+* L)
    (hσ : Function.Involutive σ) (hσc : Continuous σ)
    (q : (borelU σ 3).U) :
    ∃ (x' : L) (f : L → skew σ), Continuous f ∧
      ∀ (x : L) (t : skew σ),
        unipotentCoordinates σ hσ hσc (x, t) * q =
          unipotentCoordinates σ hσ hσc (x + x', t + f x) := by
  obtain ⟨⟨x', t'⟩, rfl⟩ := (unipotentCoordinates σ hσ hσc).surjective q
  refine ⟨x', fun x => t' + shear σ hσ x x',
    continuous_const.add (continuous_shear_right σ hσ hσc x'), ?_⟩
  intro x t
  change centeredUnipotent σ hσ x t * centeredUnipotent σ hσ x' t' =
    centeredUnipotent σ hσ (x + x') (t + (t' + shear σ hσ x x'))
  rw [centeredUnipotent_mul, add_assoc]

/-- The diagonal relations of the actual torus, derived from the original
unitary inverse equation. -/
theorem torus_diagonal_inverse (σ : L →+* L) (d : torusU σ 3) (i : Fin 3) :
    ((d.val i : L)⁻¹) = σ (d.val i.rev : L) := by
  have h := (mem_GU_iff σ 3 (diagHom L (Fin 3) d.val)).1 d.property i i
  simpa only [← map_inv, diagHom_val, Matrix.diagonal_apply_eq,
    Pi.inv_apply, Units.val_inv_eq_inv_val] using h

theorem torus_middle_norm_one (σ : L →+* L) (d : torusU σ 3) :
    (d.val 1 : L) * σ (d.val 1 : L) = 1 := by
  have h : (d.val 1 : L)⁻¹ = σ (d.val 1 : L) := torus_diagonal_inverse σ d 1
  rw [← h, mul_inv_cancel₀ (d.val 1).ne_zero]

theorem torus_middle_normUnit_one (σ : L →+* L) (d : torusU σ 3) :
    normUnit σ (d.val 1) = 1 := by
  apply Units.ext
  exact torus_middle_norm_one σ d

theorem torus_last_inverse (σ : L →+* L) (d : torusU σ 3) :
    (d.val 2 : L)⁻¹ = σ (d.val 0 : L) := torus_diagonal_inverse σ d 2

/-- Conjugation in the *original* radical.  The first block is `a/b` and
the second is the norm of `a`; no uniformizer is fixed by conjugation here. -/
theorem unipotentCoordinates_conj (σ : L →+* L) (hσ : Function.Involutive σ)
    (hσc : Continuous σ) (d : torusU σ 3) (x : L) (t : skew σ) :
    conjAut (borelU σ 3).U
        ⟨(borelU σ 3).s d, (borelU σ 3).Q_le_normalizer ((borelU σ 3).s_mem d)⟩
        (unipotentCoordinates σ hσ hσc (x, t)) =
      unipotentCoordinates σ hσ hσc
        (((d.val 0 : L) / (d.val 1 : L)) * x, normScale σ hσ (d.val 0) t) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change (diagHom L (Fin 3) d.val).val * unipotentMatrix σ x (centeredY σ x t) *
      ((diagHom L (Fin 3) d.val)⁻¹).val =
    unipotentMatrix σ (((d.val 0 : L) / (d.val 1 : L)) * x)
      (centeredY σ (((d.val 0 : L) / (d.val 1 : L)) * x)
        (normScale σ hσ (d.val 0) t))
  rw [← map_inv, diagHom_val, diagHom_val,
    centeredY_normScale σ hσ (d.val 0) (d.val 1) (torus_middle_norm_one σ d)]
  have hb := torus_middle_norm_one σ d
  have hc := torus_last_inverse σ d
  have hbi : (d.val 1 : L)⁻¹ = σ (d.val 1 : L) := torus_diagonal_inverse σ d 1
  have hsb : (σ (d.val 1 : L))⁻¹ = (d.val 1 : L) := by rw [← hbi, inv_inv]
  have hnc : (d.val 2 : L) * σ (d.val 0 : L) = 1 := by
    rw [← hc, mul_inv_cancel₀ (d.val 2).ne_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, unipotentMatrix,
      Pi.inv_apply, Units.val_inv_eq_inv_val, hc, hbi, hsb, hb, hnc,
      map_mul, map_div₀, div_eq_mul_inv, sigma_squared σ hσ] <;> ring

#print axioms unipotentUnitary_mem
#print axioms radicalMatrix_12
#print axioms radicalMatrix_trace
#print axioms unipotentCoordinateEquiv
#print axioms centeredUnipotent_mul
#print axioms unipotentCoordinates
#print axioms unipotentCoordinates_right_translation
#print axioms torus_middle_norm_one
#print axioms unipotentCoordinates_conj

end K124.UnitaryNeighbors.RankThreeHaar
