import HeckeAction2Rows00
import HeckeAction2FastRows01
import HeckeAction2FastRows02
import HeckeAction2FastRows03
import HeckeAction2FastRows04
import HeckeAction2FastRows05
import HeckeAction2Rows06
import HeckeAction2FastRows07
import HeckeAction2FastRows08
import HeckeAction2FastRows09
import HeckeAction2FastRows10

namespace K124.UnitaryNeighbors.StoredActionRows2

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- All entries of the stored action pass the exact factor-two row comparison. -/
theorem entries (r c : Fin 550) :
    readZero (storedQuadraticRow EisensteinStoredEvaluation.setup Probe2.table r) c.val =
      2 * EisensteinRecovery.action2 r c := by
  by_cases hi0 : r.val < 50
  · rw [← storedQuadraticRowWithPowers_eq 62 EisensteinStoredEvaluation.setup Probe2.table r]
    exact ((checkBlock_sound _ _ _ block_00).2 r (Nat.zero_le _) hi0).2 c
  by_cases hi1 : r.val < 100
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe2.table r]
    simpa only [matrixOfActionArchive_two] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe2.table) actionArchive2
        ⟨50, 100⟩ block_01 r c (le_of_not_gt hi0) hi1
  by_cases hi2 : r.val < 150
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe2.table r]
    simpa only [matrixOfActionArchive_two] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe2.table) actionArchive2
        ⟨100, 150⟩ block_02 r c (le_of_not_gt hi1) hi2
  by_cases hi3 : r.val < 200
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe2.table r]
    simpa only [matrixOfActionArchive_two] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe2.table) actionArchive2
        ⟨150, 200⟩ block_03 r c (le_of_not_gt hi2) hi3
  by_cases hi4 : r.val < 250
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe2.table r]
    simpa only [matrixOfActionArchive_two] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe2.table) actionArchive2
        ⟨200, 250⟩ block_04 r c (le_of_not_gt hi3) hi4
  by_cases hi5 : r.val < 300
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe2.table r]
    simpa only [matrixOfActionArchive_two] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe2.table) actionArchive2
        ⟨250, 300⟩ block_05 r c (le_of_not_gt hi4) hi5
  by_cases hi6 : r.val < 350
  · rw [← storedQuadraticRowWithPowers_eq 62 EisensteinStoredEvaluation.setup Probe2.table r]
    exact ((checkBlock_sound _ _ _ block_06).2 r (le_of_not_gt hi5) hi6).2 c
  by_cases hi7 : r.val < 400
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe2.table r]
    simpa only [matrixOfActionArchive_two] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe2.table) actionArchive2
        ⟨350, 400⟩ block_07 r c (le_of_not_gt hi6) hi7
  by_cases hi8 : r.val < 450
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe2.table r]
    simpa only [matrixOfActionArchive_two] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe2.table) actionArchive2
        ⟨400, 450⟩ block_08 r c (le_of_not_gt hi7) hi8
  by_cases hi9 : r.val < 500
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe2.table r]
    simpa only [matrixOfActionArchive_two] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe2.table) actionArchive2
        ⟨450, 500⟩ block_09 r c (le_of_not_gt hi8) hi9
  rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe2.table r]
  simpa only [matrixOfActionArchive_two] using
    checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe2.table) actionArchive2
      ⟨500, 550⟩ block_10 r c (le_of_not_gt hi9) r.isLt

#print axioms entries

end K124.UnitaryNeighbors.StoredActionRows2
