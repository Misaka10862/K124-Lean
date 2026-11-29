import EisensteinRecoveryData
import GaussianPairData
import QuadraticNeighborRowCertificate

/-! Decode each stored action table once per block and reuse its rows. -/

namespace K124.UnitaryNeighbors

open QuadraticNeighborRowCertificate

private def decodeAction (blocks : Array String) : Array (Array ℤ) :=
  blocks.foldl (fun acc block => acc ++ (block.splitOn "\n").toArray.map fun line =>
    (line.splitOn " ").toArray.map fun value => value.toInt?.getD 0) #[]

def actionArchive2 := decodeAction EisensteinRecovery.actionTwoText
def actionArchive3 := decodeAction GaussianPair.actionText
def actionArchive5 := decodeAction EisensteinRecovery.actionFiveText

def matrixOfActionArchive {d : ℕ} (rows : Array (Array ℤ)) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => (rows[i.val]!)[j.val]!

theorem matrixOfActionArchive_two : matrixOfActionArchive actionArchive2 = EisensteinRecovery.action2 := rfl
theorem matrixOfActionArchive_three : matrixOfActionArchive actionArchive3 = GaussianPair.action := rfl
theorem matrixOfActionArchive_five : matrixOfActionArchive actionArchive5 = EisensteinRecovery.action5 := rfl

/-- The archive is a strict argument so `checkBlock` closes over its decoded value. -/
def checkActionArchiveBlock {d : ℕ} (row : Fin d → Array ℤ) (archive : Array (Array ℤ))
    (B : RowBlock) : Bool := checkBlock row (matrixOfActionArchive archive) B

theorem checkActionArchiveBlock_entry {d : ℕ} (row : Fin d → Array ℤ) (archive : Array (Array ℤ))
    (B : RowBlock) (h : checkActionArchiveBlock row archive B = true) (i j : Fin d)
    (hlo : B.lo ≤ i.val) (hhi : i.val < B.hi) :
    readZero (row i) j.val = 2 * matrixOfActionArchive archive i j :=
  ((checkBlock_sound row _ B h).2 i hlo hhi).2 j

#print axioms matrixOfActionArchive_two
#print axioms matrixOfActionArchive_three
#print axioms matrixOfActionArchive_five
#print axioms checkActionArchiveBlock_entry

end K124.UnitaryNeighbors
