import UnitaryStoredRowPowerCache
import UnitaryStoredNeighbors2
import EisensteinStoredEvaluationData
import EisensteinRecoveryData

namespace K124.UnitaryNeighbors.StoredActionRows2

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem block_06 :
    checkBlock (storedQuadraticRowWithPowers 62 EisensteinStoredEvaluation.setup Probe2.table) EisensteinRecovery.action2 ⟨300, 350⟩ = true := by
  native_decide

#print axioms block_06

end K124.UnitaryNeighbors.StoredActionRows2
