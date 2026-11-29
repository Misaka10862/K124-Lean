import UnitaryExactRowFastTrace
import HeckeArchivedActionCache
import UnitaryStoredNeighbors5
import EisensteinStoredEvaluationData
import EisensteinRecoveryData

namespace K124.UnitaryNeighbors.StoredActionRows5

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem block_01 :
    checkActionArchiveBlock (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5 ⟨25, 50⟩ = true := by
  native_decide

#print axioms block_01

end K124.UnitaryNeighbors.StoredActionRows5
