import GaussianStoredEvaluationData
import GaussianPairData

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124.UnitaryPolynomial.GaussianStoredEvaluation

/-- The signed orbit evaluations agree with the previously checked exact matrix. -/
theorem entries : setup.rowsMatch GaussianPair.evaluation := by native_decide

#print axioms entries

end K124.UnitaryPolynomial.GaussianStoredEvaluation
