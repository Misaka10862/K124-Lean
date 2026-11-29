import UnitaryStoredRowInput
import UnitaryStoredNeighbors2
import UnitaryStoredNeighbors3
import UnitaryStoredNeighbors5
import EisensteinStoredEvaluationData
import GaussianStoredEvaluationData
import EisensteinRecoveryData
import GaussianPairData

/-! Compare the first complete row at each of the three probes by exact integer computation. -/

namespace K124.UnitaryNeighbors

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem storedFirstActionRow_two :
    checkBlock (storedQuadraticRow EisensteinStoredEvaluation.setup Probe2.table)
      EisensteinRecovery.action2 ⟨0, 1⟩ = true := by
  native_decide

theorem storedFirstActionRow_three :
    checkBlock (storedQuadraticRow GaussianStoredEvaluation.setup Probe3.table)
      GaussianPair.action ⟨0, 1⟩ = true := by
  native_decide

theorem storedFirstActionRow_five :
    checkBlock (storedQuadraticRow EisensteinStoredEvaluation.setup Probe5.table)
      EisensteinRecovery.action5 ⟨0, 1⟩ = true := by
  native_decide

#print axioms storedFirstActionRow_two
#print axioms storedFirstActionRow_three
#print axioms storedFirstActionRow_five

end K124.UnitaryNeighbors
