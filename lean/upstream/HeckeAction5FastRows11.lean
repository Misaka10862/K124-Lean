import UnitaryExactRowFastTrace
import HeckeArchivedActionCache
import UnitaryStoredNeighbors5
import EisensteinStoredEvaluationData
import EisensteinRecoveryData

namespace K124.UnitaryNeighbors.StoredActionRows5

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem block_11 :
    checkActionArchiveBlock (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5 ⟨275, 300⟩ = true := by
  native_decide

#print axioms block_11

end K124.UnitaryNeighbors.StoredActionRows5
