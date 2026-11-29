import UnitaryEvaluationSetupForms
import EisensteinStoredEvaluationRows
import EisensteinRecoveryRank
import GaussianStoredEvaluationRows
import GaussianStoredEvaluationRank

/-! The stored columns give bases of the actual negative full-level form spaces. -/

namespace K124.UnitaryPolynomial

open NumberField InfinitePlace Module Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
open HeckeEvaluationCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def primitiveUnit (r : ℕ) [NeZero r] : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp r (NeZero.ne r)).isUnit (NeZero.ne r)).unit

private theorem primitiveUnit_isPrimitiveRoot (r : ℕ) [NeZero r] :
    IsPrimitiveRoot (primitiveUnit r) r :=
  (Complex.isPrimitiveRoot_exp r (NeZero.ne r)).isUnit_unit (NeZero.ne r)

private theorem castDetIsUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : A.det ≠ 0) :
    IsUnit (A.map (Int.castRingHom ℂ)).det := by
  change IsUnit (A.map fun z : ℤ => (z : ℂ)).det
  rw [← Int.cast_det]
  exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr h)

namespace EisensteinStoredEvaluation

variable (w : {v : InfinitePlace (Kstar 3) // IsComplex v})

abbrev Space := negativePolynomialLevelForms (Kstar 3) w.val 60

def evaluate : Space w →ₗ[ℂ] (EisensteinRecovery.I → ℂ) :=
  setup.formEvaluation (Kstar 3) w 60 points

def seed : EisensteinRecovery.I → Space w :=
  setup.seedForm (Kstar 3) w 60 (eisensteinLowRankUnitaryClassSet w 3 (by decide))
    (kstar 3 Nat.prime_three (by norm_num)).2.2.1 (eisensteinEmbeddedNormOneInteger_iff w.val)
    (primitiveUnit 6) (primitiveUnit_isPrimitiveRoot 6) seeds

theorem matrix_eq : EisensteinRecovery.evaluation.map (Int.castRingHom ℂ) =
    evaluationMatrix (evaluate w) (seed w) := by
  unfold evaluate seed
  exact setup.storedMatrix_formEvaluation (Kstar 3) w 60 _ _ _ _ _
    EisensteinRecovery.evaluation points seeds terms entries

theorem evaluationDetUnit : IsUnit (evaluationMatrix (evaluate w) (seed w)).det := by
  rw [← matrix_eq]
  exact castDetIsUnit _ EisensteinRecovery.evaluationDeterminantNonzero

def coordinates : (EisensteinRecovery.I → ℂ) ≃ₗ[ℂ] Space w := by
  have hd := eisensteinNegativePolynomialLevelForms_dim w
  letI : FiniteDimensional ℂ (Space w) := FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  have hdim : finrank ℂ (Space w) ≤ Fintype.card EisensteinRecovery.I :=
    le_of_eq (hd.trans (Fintype.card_fin 550).symm)
  refine synthesisEquiv (ι := EisensteinRecovery.I) (K := ℂ) (W := Space w)
    (evaluate w) (seed w) hdim ?_
  exact evaluationDetUnit w

end EisensteinStoredEvaluation

namespace GaussianStoredEvaluation

variable (w : {v : InfinitePlace GaussianField // IsComplex v})

abbrev Space := negativePolynomialLevelForms GaussianField w.val 60

def evaluate : Space w →ₗ[ℂ] (GaussianPair.I → ℂ) :=
  setup.formEvaluation GaussianField w 60 points

def seed : GaussianPair.I → Space w :=
  setup.seedForm GaussianField w 60 (gaussianLowRankUnitaryClassSet w 3 (by decide))
    gaussianFinrank (gaussianEmbeddedNormOneInteger_iff w.val)
    (primitiveUnit 4) (primitiveUnit_isPrimitiveRoot 4) seeds

theorem matrix_eq : GaussianPair.evaluation.map (Int.castRingHom ℂ) =
    evaluationMatrix (evaluate w) (seed w) := by
  unfold evaluate seed
  exact setup.storedMatrix_formEvaluation GaussianField w 60 _ _ _ _ _
    GaussianPair.evaluation points seeds terms entries

theorem evaluationDetUnit : IsUnit (evaluationMatrix (evaluate w) (seed w)).det := by
  rw [← matrix_eq]
  exact castDetIsUnit _ GaussianPair.evaluationDeterminantNonzero

def coordinates : (GaussianPair.I → ℂ) ≃ₗ[ℂ] Space w := by
  have hd := gaussianNegativePolynomialLevelForms_dim w
  letI : FiniteDimensional ℂ (Space w) := FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  have hdim : finrank ℂ (Space w) ≤ Fintype.card GaussianPair.I :=
    le_of_eq (hd.trans (Fintype.card_fin 1240).symm)
  refine synthesisEquiv (ι := GaussianPair.I) (K := ℂ) (W := Space w)
    (evaluate w) (seed w) hdim ?_
  exact evaluationDetUnit w

end GaussianStoredEvaluation

#print axioms EisensteinStoredEvaluation.matrix_eq
#print axioms EisensteinStoredEvaluation.coordinates
#print axioms GaussianStoredEvaluation.matrix_eq
#print axioms GaussianStoredEvaluation.coordinates

end

end K124.UnitaryPolynomial
