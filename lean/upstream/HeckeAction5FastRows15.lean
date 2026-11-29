import UnitaryExactRowFastTrace
import HeckeArchivedActionCache
import UnitaryStoredNeighbors5
import EisensteinStoredEvaluationData
import EisensteinRecoveryData

namespace K124.UnitaryNeighbors.StoredActionRows5

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem block_15 :
    checkActionArchiveBlock (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5 ⟨375, 400⟩ = true := by
  native_decide

#print axioms block_15

end K124.UnitaryNeighbors.StoredActionRows5
