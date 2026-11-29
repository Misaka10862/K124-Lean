import HeckeArchivedActionCache
import UnitaryExactRowFastTrace
import UnitaryStoredNeighbors2
import UnitaryStoredNeighbors3
import UnitaryStoredNeighbors5
import EisensteinStoredEvaluationData
import GaussianStoredEvaluationData

/-! Verify one noninitial row at each probe with a materialized action archive. -/

namespace K124.UnitaryNeighbors

open UnitaryPolynomial

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem checkedActionArchivePilot_two :
    checkActionArchiveBlock (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe2.table)
      actionArchive2 ⟨324, 325⟩ = true := by native_decide

theorem checkedActionArchivePilot_three :
    checkActionArchiveBlock (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table)
      actionArchive3 ⟨1, 2⟩ = true := by native_decide

theorem checkedActionArchivePilot_five :
    checkActionArchiveBlock (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table)
      actionArchive5 ⟨1, 2⟩ = true := by native_decide

#print axioms checkedActionArchivePilot_two
#print axioms checkedActionArchivePilot_three
#print axioms checkedActionArchivePilot_five

end K124.UnitaryNeighbors
