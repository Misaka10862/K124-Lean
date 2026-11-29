import UnitaryExactRowFastTrace
import HeckeArchivedActionCache
import UnitaryStoredNeighbors3
import GaussianStoredEvaluationData
import GaussianPairData

namespace K124.UnitaryNeighbors.StoredActionRows3

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem block_08 :
    checkActionArchiveBlock (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3 ⟨320, 360⟩ = true := by
  native_decide

#print axioms block_08

end K124.UnitaryNeighbors.StoredActionRows3
