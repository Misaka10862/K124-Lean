import HeckeAction3FastRows00
import HeckeAction3FastRows01
import HeckeAction3FastRows02
import HeckeAction3FastRows03
import HeckeAction3FastRows04
import HeckeAction3FastRows05
import HeckeAction3FastRows06
import HeckeAction3FastRows07
import HeckeAction3FastRows08
import HeckeAction3FastRows09
import HeckeAction3FastRows10
import HeckeAction3FastRows11
import HeckeAction3FastRows12
import HeckeAction3FastRows13
import HeckeAction3FastRows14
import HeckeAction3FastRows15
import HeckeAction3FastRows16
import HeckeAction3FastRows17
import HeckeAction3FastRows18
import HeckeAction3FastRows19
import HeckeAction3FastRows20
import HeckeAction3FastRows21
import HeckeAction3FastRows22
import HeckeAction3FastRows23
import HeckeAction3FastRows24
import HeckeAction3FastRows25
import HeckeAction3FastRows26
import HeckeAction3FastRows27
import HeckeAction3FastRows28
import HeckeAction3FastRows29
import HeckeAction3FastRows30

namespace K124.UnitaryNeighbors.StoredActionRows3

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- All entries of the stored action pass the exact factor-two row comparison. -/
theorem entries (r c : Fin 1240) :
    readZero (storedQuadraticRow GaussianStoredEvaluation.setup Probe3.table r) c.val =
      2 * GaussianPair.action r c := by
  by_cases hi0 : r.val < 40
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨0, 40⟩ block_00 r c (Nat.zero_le _) hi0
  by_cases hi1 : r.val < 80
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨40, 80⟩ block_01 r c (le_of_not_gt hi0) hi1
  by_cases hi2 : r.val < 120
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨80, 120⟩ block_02 r c (le_of_not_gt hi1) hi2
  by_cases hi3 : r.val < 160
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨120, 160⟩ block_03 r c (le_of_not_gt hi2) hi3
  by_cases hi4 : r.val < 200
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨160, 200⟩ block_04 r c (le_of_not_gt hi3) hi4
  by_cases hi5 : r.val < 240
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨200, 240⟩ block_05 r c (le_of_not_gt hi4) hi5
  by_cases hi6 : r.val < 280
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨240, 280⟩ block_06 r c (le_of_not_gt hi5) hi6
  by_cases hi7 : r.val < 320
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨280, 320⟩ block_07 r c (le_of_not_gt hi6) hi7
  by_cases hi8 : r.val < 360
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨320, 360⟩ block_08 r c (le_of_not_gt hi7) hi8
  by_cases hi9 : r.val < 400
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨360, 400⟩ block_09 r c (le_of_not_gt hi8) hi9
  by_cases hi10 : r.val < 440
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨400, 440⟩ block_10 r c (le_of_not_gt hi9) hi10
  by_cases hi11 : r.val < 480
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨440, 480⟩ block_11 r c (le_of_not_gt hi10) hi11
  by_cases hi12 : r.val < 520
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨480, 520⟩ block_12 r c (le_of_not_gt hi11) hi12
  by_cases hi13 : r.val < 560
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨520, 560⟩ block_13 r c (le_of_not_gt hi12) hi13
  by_cases hi14 : r.val < 600
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨560, 600⟩ block_14 r c (le_of_not_gt hi13) hi14
  by_cases hi15 : r.val < 640
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨600, 640⟩ block_15 r c (le_of_not_gt hi14) hi15
  by_cases hi16 : r.val < 680
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨640, 680⟩ block_16 r c (le_of_not_gt hi15) hi16
  by_cases hi17 : r.val < 720
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨680, 720⟩ block_17 r c (le_of_not_gt hi16) hi17
  by_cases hi18 : r.val < 760
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨720, 760⟩ block_18 r c (le_of_not_gt hi17) hi18
  by_cases hi19 : r.val < 800
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨760, 800⟩ block_19 r c (le_of_not_gt hi18) hi19
  by_cases hi20 : r.val < 840
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨800, 840⟩ block_20 r c (le_of_not_gt hi19) hi20
  by_cases hi21 : r.val < 880
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨840, 880⟩ block_21 r c (le_of_not_gt hi20) hi21
  by_cases hi22 : r.val < 920
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨880, 920⟩ block_22 r c (le_of_not_gt hi21) hi22
  by_cases hi23 : r.val < 960
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨920, 960⟩ block_23 r c (le_of_not_gt hi22) hi23
  by_cases hi24 : r.val < 1000
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨960, 1000⟩ block_24 r c (le_of_not_gt hi23) hi24
  by_cases hi25 : r.val < 1040
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨1000, 1040⟩ block_25 r c (le_of_not_gt hi24) hi25
  by_cases hi26 : r.val < 1080
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨1040, 1080⟩ block_26 r c (le_of_not_gt hi25) hi26
  by_cases hi27 : r.val < 1120
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨1080, 1120⟩ block_27 r c (le_of_not_gt hi26) hi27
  by_cases hi28 : r.val < 1160
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨1120, 1160⟩ block_28 r c (le_of_not_gt hi27) hi28
  by_cases hi29 : r.val < 1200
  · rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
    simpa only [matrixOfActionArchive_three] using
      checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
        ⟨1160, 1200⟩ block_29 r c (le_of_not_gt hi28) hi29
  rw [← storedQuadraticRowFast_eq 62 GaussianStoredEvaluation.setup Probe3.table r]
  simpa only [matrixOfActionArchive_three] using
    checkActionArchiveBlock_entry (storedQuadraticRowFast 62 GaussianStoredEvaluation.setup Probe3.table) actionArchive3
      ⟨1200, 1240⟩ block_30 r c (le_of_not_gt hi29) r.isLt

#print axioms entries

end K124.UnitaryNeighbors.StoredActionRows3
