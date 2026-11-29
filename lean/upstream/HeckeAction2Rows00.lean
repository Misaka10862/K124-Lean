import UnitaryStoredRowPowerCache
import UnitaryStoredNeighbors2
import EisensteinStoredEvaluationData
import EisensteinRecoveryData

namespace K124.UnitaryNeighbors.StoredActionRows2

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem block_00 :
    checkBlock (storedQuadraticRowWithPowers 62 EisensteinStoredEvaluation.setup Probe2.table) EisensteinRecovery.action2 ⟨0, 50⟩ = true := by
  native_decide

#print axioms block_00

end K124.UnitaryNeighbors.StoredActionRows2
