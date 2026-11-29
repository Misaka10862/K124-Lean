import GaussianPairData
import VerifiedRowDeterminantFast
import Mathlib.Algebra.Field.ZMod

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124.GaussianPair

local instance : Fact (Nat.Prime 1000003) := ⟨by native_decide⟩

private def evaluationModRankPrime : Matrix I I (ZMod 1000003) :=
  evaluation.map fun z => (z : ZMod 1000003)

private theorem evaluationRankCheck :
    FastRowDeterminant.determinantByReduction (FastRowDeterminant.ofMatrix evaluationModRankPrime) =
      some (710421 : ZMod 1000003) := by
  native_decide

theorem evaluationDeterminantNonzero : evaluation.det ≠ 0 := by
  have h : evaluationModRankPrime.det = (710421 : ZMod 1000003) := by
    simpa only [FastRowDeterminant.asMatrixOfMatrix] using
      FastRowDeterminant.determinantByReductionSound _ _ evaluationRankCheck
  have hn : (710421 : ZMod 1000003) ≠ 0 := by decide
  intro hz
  apply hn
  rw [← h, evaluationModRankPrime, ← Int.cast_det, hz, Int.cast_zero]

#print axioms evaluationDeterminantNonzero

end K124.GaussianPair
