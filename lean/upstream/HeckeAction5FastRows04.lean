import UnitaryExactRowFastTrace
import HeckeArchivedActionCache
import UnitaryStoredNeighbors5
import EisensteinStoredEvaluationData
import EisensteinRecoveryData

namespace K124.UnitaryNeighbors.StoredActionRows5

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem block_04 :
    checkActionArchiveBlock (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5 ⟨100, 125⟩ = true := by
  native_decide

#print axioms block_04

end K124.UnitaryNeighbors.StoredActionRows5
