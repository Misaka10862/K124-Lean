import SpectralPencil
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Full-space evaluation and spectral transfer from the supplied proof. -/

noncomputable section
open scoped BigOperators Matrix

namespace K124
namespace HeckeEvaluationCoordinates

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Synthesis from a proposed finite family. -/
def synthesis (b : ι → V) : (ι → R) →ₗ[R] V where
  toFun c := ∑ j, c j • b j
  map_add' c d := by
    simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp [Pi.smul_apply, smul_smul, Finset.smul_sum]

/-- Entry `(i,j)` is the value of functional `i` on candidate vector `j`. -/
def evaluationMatrix (ev : V →ₗ[R] (ι → R)) (b : ι → V) : Matrix ι ι R :=
  Matrix.of fun i j => ev (b j) i

/-- The finite matrix records evaluation of every synthesized vector. -/
theorem eval_synthesis (ev : V →ₗ[R] (ι → R)) (b : ι → V) (c : ι → R) :
    ev (synthesis (R := R) b c) = evaluationMatrix ev b *ᵥ c := by
  change ev (∑ j, c j • b j) = _
  rw [map_sum]
  ext i
  simp [evaluationMatrix, Matrix.mulVec, dotProduct, mul_comm]

/-- This version applies the operator to actual vectors before evaluation. -/
theorem eval_operator_synthesis (ev : V →ₗ[R] (ι → R))
    (T : V →ₗ[R] V) (b : ι → V) (c : ι → R) :
    ev (T (synthesis (R := R) b c)) = evaluationMatrix (ev.comp T) b *ᵥ c :=
  eval_synthesis (ev.comp T) b c

/-- Nonsingular evaluation proves that the proposed vectors are independent. -/
theorem synthesis_injective (ev : V →ₗ[R] (ι → R)) (b : ι → V)
    (hE : IsUnit (evaluationMatrix ev b).det) :
    Function.Injective (synthesis (R := R) b) := by
  intro c d hcd
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 hE)
  simpa only [eval_synthesis] using congrArg ev hcd

/-- A complete spanning family plus an invertible pencil excludes a target
spectral value. Works over any commutative ring. -/
theorem eq_zero_of_eigen_of_surjective_synthesis
    (ev : V →ₗ[R] (ι → R)) (T : V →ₗ[R] V) (b : ι → V)
    (hspan : Function.Surjective (synthesis (R := R) b)) (t : R)
    (hP : IsUnit
      (t • evaluationMatrix ev b - evaluationMatrix (ev.comp T) b).det)
    {v : V} (heig : T v = t • v) : v = 0 := by
  obtain ⟨c, hc⟩ := hspan v
  have hBc : evaluationMatrix (ev.comp T) b *ᵥ c =
      t • (evaluationMatrix ev b *ᵥ c) := by
    rw [← eval_operator_synthesis, hc, heig, map_smul,
      ← hc, eval_synthesis]
  have hker :
      (t • evaluationMatrix ev b - evaluationMatrix (ev.comp T) b) *ᵥ c = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hBc, sub_self]
  have hc0 := SpectralPencil.eq_zero_of_mulVec_eq_zero_of_isUnit_det _ hP hker
  rw [← hc, hc0, map_zero]

section Field
variable {K : Type*} [Field K]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Independent vectors reaching the dimension bound span the finite-dimensional space. -/
theorem synthesis_bijective_of_finrank_le
    (ev : W →ₗ[K] (ι → K)) (b : ι → W)
    (hdim : Module.finrank K W ≤ Fintype.card ι)
    (hE : IsUnit (evaluationMatrix ev b).det) :
    Function.Bijective (synthesis (R := K) b) := by
  have hinj := synthesis_injective ev b hE
  have hlower : Module.finrank K (ι → K) ≤ Module.finrank K W := by
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact Submodule.finrank_le _
  have hupper : Module.finrank K W ≤ Module.finrank K (ι → K) := by
    simpa only [Module.finrank_fintype_fun_eq_card] using hdim
  have heq : Module.finrank K (ι → K) = Module.finrank K W :=
    Nat.le_antisymm hlower hupper
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩

/-- The coordinate equivalence furnished by the evaluation and dimension bounds. -/
noncomputable def synthesisEquiv
    (ev : W →ₗ[K] (ι → K)) (b : ι → W)
    (hdim : Module.finrank K W ≤ Fintype.card ι)
    (hE : IsUnit (evaluationMatrix ev b).det) : (ι → K) ≃ₗ[K] W :=
  LinearEquiv.ofBijective (synthesis (R := K) b)
    (synthesis_bijective_of_finrank_le ev b hdim hE)

/-- Evaluation is faithful on the whole finite-dimensional space. -/
theorem evaluation_injective_of_finrank_le
    (ev : W →ₗ[K] (ι → K)) (b : ι → W)
    (hdim : Module.finrank K W ≤ Fintype.card ι)
    (hE : IsUnit (evaluationMatrix ev b).det) : Function.Injective ev := by
  have hbij := synthesis_bijective_of_finrank_le ev b hdim hE
  intro v w hvw
  obtain ⟨c, rfl⟩ := hbij.2 v
  obtain ⟨d, rfl⟩ := hbij.2 w
  have hcd : c = d := by
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 hE)
    simpa only [eval_synthesis] using hvw
  exact congrArg (synthesis (R := K) b) hcd

/-- The matrix identity `E * A = B` gives an operator identity on every vector. -/
theorem operator_eq_of_evaluation_matrix_identity
    (ev : W →ₗ[K] (ι → K)) (T : W →ₗ[K] W) (b : ι → W)
    (hdim : Module.finrank K W ≤ Fintype.card ι)
    (hE : IsUnit (evaluationMatrix ev b).det)
    (A : Matrix ι ι K)
    (hEA : evaluationMatrix ev b * A = evaluationMatrix (ev.comp T) b)
    (c : ι → K) : T (synthesis (R := K) b c) = synthesis (R := K) b (A *ᵥ c) := by
  apply evaluation_injective_of_finrank_le ev b hdim hE
  rw [eval_operator_synthesis, eval_synthesis, Matrix.mulVec_mulVec, hEA]

/-- The denominator-cleared operator identity used by `E * R = 2 * B`. -/
theorem scaled_operator_eq_of_matrix_identity
    (ev : W →ₗ[K] (ι → K)) (T : W →ₗ[K] W) (b : ι → W)
    (hdim : Module.finrank K W ≤ Fintype.card ι)
    (hE : IsUnit (evaluationMatrix ev b).det)
    (A : Matrix ι ι K) (d : K)
    (hEA : evaluationMatrix ev b * A = d • evaluationMatrix (ev.comp T) b)
    (c : ι → K) : synthesis (R := K) b (A *ᵥ c) = d • T (synthesis (R := K) b c) := by
  apply evaluation_injective_of_finrank_le ev b hdim hE
  rw [eval_synthesis, Matrix.mulVec_mulVec, hEA, Matrix.smul_mulVec,
    map_smul, eval_operator_synthesis]

/-- Full-space spectral exclusion from a dimension bound and two matrix conditions. -/
theorem eq_zero_of_eigen_of_finrank_le
    (ev : W →ₗ[K] (ι → K)) (T : W →ₗ[K] W) (b : ι → W)
    (hdim : Module.finrank K W ≤ Fintype.card ι)
    (hE : IsUnit (evaluationMatrix ev b).det) (t : K)
    (hP : IsUnit
      (t • evaluationMatrix ev b - evaluationMatrix (ev.comp T) b).det)
    {v : W} (heig : T v = t • v) : v = 0 := by
  exact eq_zero_of_eigen_of_surjective_synthesis ev T b
    (synthesis_bijective_of_finrank_le ev b hdim hE).2 t hP heig

/-- A nonzero eigenvector of the given operator yields a nonzero vector of the
integral pencil when the two stored matrices realize its evaluation maps. -/
theorem pencilEigenvectorOfEvaluation {R : Type*} [CommRing R] (φ : R →+* K)
    (ev : W →ₗ[K] (ι → K)) (T : W →ₗ[K] W) (b : ι → W)
    (hdim : Module.finrank K W ≤ Fintype.card ι)
    (hE : IsUnit (evaluationMatrix ev b).det)
    (E B : Matrix ι ι R)
    (hEval : E.map φ = evaluationMatrix ev b)
    (hOp : B.map φ = evaluationMatrix (ev.comp T) b)
    {a : K} {w : W} (hw : w ≠ 0) (heig : T w = a • w) :
    ∃ c : ι → K, c ≠ 0 ∧ (B.map φ).mulVec c = a • (E.map φ).mulVec c := by
  obtain ⟨c, hc⟩ := (synthesis_bijective_of_finrank_le ev b hdim hE).2 w
  refine ⟨c, ?_, ?_⟩
  · intro hz
    apply hw
    rw [← hc, hz, map_zero]
  · rw [hOp, hEval, ← eval_operator_synthesis, hc, heig, map_smul,
      ← hc, eval_synthesis]

/-- The composite-modulus determinant certificate applies to every integral
eigenvalue of the operator on the complete space. -/
theorem unitDifferenceOfEvaluationResidue {R : Type*} [CommRing R] [IsLocalRing R]
    (φ : R →+* K) (hφ : Function.Injective φ)
    (ev : W →ₗ[K] (ι → K)) (T : W →ₗ[K] W) (b : ι → W)
    (hdim : Module.finrank K W ≤ Fintype.card ι)
    (hE : IsUnit (evaluationMatrix ev b).det)
    (E B : Matrix ι ι R)
    (hEval : E.map φ = evaluationMatrix ev b)
    (hOp : B.map φ = evaluationMatrix (ev.comp T) b)
    {t a k : R} {d H x y ell : ℤ}
    (hbez : x * d + y * H = 1) (hellH : ell ∣ H)
    (hell : ¬ IsUnit (ell : R))
    (hcongr : (t • E - B).det = (d : R) + (H : R) * k)
    {w : W} (hw : w ≠ 0) (heig : T w = φ a • w) :
    IsUnit (t - a) := by
  obtain ⟨c, hc, hmatrix⟩ :=
    pencilEigenvectorOfEvaluation φ ev T b hdim hE E B hEval hOp hw heig
  exact SpectralPencil.isUnit_sub_from_integer_residue_certificate φ hφ E B
    hbez hellH hell hcongr hc hmatrix

end Field
#print axioms synthesis_bijective_of_finrank_le
#print axioms scaled_operator_eq_of_matrix_identity
#print axioms pencilEigenvectorOfEvaluation
#print axioms unitDifferenceOfEvaluationResidue

end HeckeEvaluationCoordinates
end K124
