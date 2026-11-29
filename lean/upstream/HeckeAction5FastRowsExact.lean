import HeckeAction5FastRows00
import HeckeAction5FastRows01
import HeckeAction5FastRows02
import HeckeAction5FastRows03
import HeckeAction5FastRows04
import HeckeAction5FastRows05
import HeckeAction5FastRows06
import HeckeAction5FastRows07
import HeckeAction5FastRows08
import HeckeAction5FastRows09
import HeckeAction5FastRows10
import HeckeAction5FastRows11
import HeckeAction5FastRows12
import HeckeAction5FastRows13
import HeckeAction5FastRows14
import HeckeAction5FastRows15
import HeckeAction5FastRows16
import HeckeAction5FastRows17
import HeckeAction5FastRows18
import HeckeAction5FastRows19
import HeckeAction5FastRows20
import HeckeAction5FastRows21

namespace K124.UnitaryNeighbors.StoredActionRows5

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- All entries of the stored action pass the exact factor-two row comparison. -/
theorem entries (r c : Fin 550) :
    readZero (storedQuadraticRow EisensteinStoredEvaluation.setup Probe5.table r) c.val =
      2 * EisensteinRecovery.action5 r c := by
  by_cases hi0 : r.val < 25
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨0, 25⟩ block_00 r c (Nat.zero_le _) hi0
  by_cases hi1 : r.val < 50
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨25, 50⟩ block_01 r c (le_of_not_gt hi0) hi1
  by_cases hi2 : r.val < 75
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨50, 75⟩ block_02 r c (le_of_not_gt hi1) hi2
  by_cases hi3 : r.val < 100
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨75, 100⟩ block_03 r c (le_of_not_gt hi2) hi3
  by_cases hi4 : r.val < 125
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨100, 125⟩ block_04 r c (le_of_not_gt hi3) hi4
  by_cases hi5 : r.val < 150
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨125, 150⟩ block_05 r c (le_of_not_gt hi4) hi5
  by_cases hi6 : r.val < 175
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨150, 175⟩ block_06 r c (le_of_not_gt hi5) hi6
  by_cases hi7 : r.val < 200
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨175, 200⟩ block_07 r c (le_of_not_gt hi6) hi7
  by_cases hi8 : r.val < 225
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨200, 225⟩ block_08 r c (le_of_not_gt hi7) hi8
  by_cases hi9 : r.val < 250
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨225, 250⟩ block_09 r c (le_of_not_gt hi8) hi9
  by_cases hi10 : r.val < 275
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨250, 275⟩ block_10 r c (le_of_not_gt hi9) hi10
  by_cases hi11 : r.val < 300
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨275, 300⟩ block_11 r c (le_of_not_gt hi10) hi11
  by_cases hi12 : r.val < 325
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨300, 325⟩ block_12 r c (le_of_not_gt hi11) hi12
  by_cases hi13 : r.val < 350
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨325, 350⟩ block_13 r c (le_of_not_gt hi12) hi13
  by_cases hi14 : r.val < 375
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨350, 375⟩ block_14 r c (le_of_not_gt hi13) hi14
  by_cases hi15 : r.val < 400
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨375, 400⟩ block_15 r c (le_of_not_gt hi14) hi15
  by_cases hi16 : r.val < 425
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨400, 425⟩ block_16 r c (le_of_not_gt hi15) hi16
  by_cases hi17 : r.val < 450
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨425, 450⟩ block_17 r c (le_of_not_gt hi16) hi17
  by_cases hi18 : r.val < 475
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨450, 475⟩ block_18 r c (le_of_not_gt hi17) hi18
  by_cases hi19 : r.val < 500
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨475, 500⟩ block_19 r c (le_of_not_gt hi18) hi19
  by_cases hi20 : r.val < 525
  · rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
    simpa only [matrixOfActionArchive_five] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
        ⟨500, 525⟩ block_20 r c (le_of_not_gt hi19) hi20
  rw [← storedQuadraticRowFast_eq 62 EisensteinStoredEvaluation.setup Probe5.table r]
  simpa only [matrixOfActionArchive_five] using
    checkActionArchiveBlock_entry (storedQuadraticRowFast 62 EisensteinStoredEvaluation.setup Probe5.table) actionArchive5
      ⟨525, 550⟩ block_21 r c (le_of_not_gt hi20) r.isLt

#print axioms entries

end K124.UnitaryNeighbors.StoredActionRows5
