import UnitaryNeighborCertificate

/- SHA-256 setup.json 30674b8d3a46c9973a7fd1109eb93db0c5255a58cc363764c135a9dfc14d9d2d
   SHA-256 setup.txt  52c95f40c01bd040cc517d7950963f51616210f8e144ec29fc6bc8531619ef84 -/

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124.UnitaryNeighbors.Probe2

private def decode (blocks : Array String) : Array (Array ℤ) :=
  blocks.foldl (fun acc block => acc ++ (block.splitOn "\n").toArray.map fun row =>
    (row.splitOn " ").toArray.map fun token => token.toInt?.getD 0) #[]

private def numerators : Array (Array ℤ) := decode #[
  r#"-2 -2 0 0 0 0 0 0 -2 -1 -1 -1 0 0 -1 -1 1 2
-2 -2 0 0 0 0 0 0 -2 -1 -1 0 0 0 -1 -1 2 1
-2 -2 0 0 0 0 0 0 -2 -1 0 -1 0 0 -1 -1 -1 1
-2 -2 0 0 0 0 0 0 -2 -1 0 1 0 0 -1 -1 1 -1
-2 -2 0 0 0 0 0 0 -2 -1 1 0 0 0 -1 -1 -2 -1
-2 -2 0 0 0 0 0 0 -2 -1 1 1 0 0 -1 -1 -1 -2
-2 -1 -1 -1 0 0 -1 -1 1 2 0 0 0 0 0 0 -2 -2
-2 -1 -1 0 0 0 -1 -1 2 1 0 0 0 0 0 0 -2 -2
-2 -1 0 -1 0 0 -1 -1 -1 1 0 0 0 0 0 0 -2 -2
-2 -1 0 0 -1 -1 -1 -1 0 0 1 2 0 0 -2 -2 0 0
-2 -1 0 0 -1 0 -1 -1 0 0 2 1 0 0 -2 -2 0 0
-2 -1 0 0 0 -1 -1 -1 0 0 -1 1 0 0 -2 -2 0 0
-2 -1 0 0 0 1 -1 -1 0 0 1 -1 0 0 -2 -2 0 0
-2 -1 0 0 1 0 -1 -1 0 0 -2 -1 0 0 -2 -2 0 0
-2 -1 0 0 1 1 -1 -1 0 0 -1 -2 0 0 -2 -2 0 0
-2 -1 0 1 0 0 -1 -1 1 -1 0 0 0 0 0 0 -2 -2
-2 -1 1 0 0 0 -1 -1 -2 -1 0 0 0 0 0 0 -2 -2
-2 -1 1 1 0 0 -1 -1 -1 -2 0 0 0 0 0 0 -2 -2"#
]

private def pairs : Array (Array ℤ) := decode #[
  r#"0 1
2 3
4 5
6 7
8 15
9 10
11 12
13 14
16 17"#
]

def table : NeighborTable (-1) 18 9 where
  numerator i := fun j k =>
    let row := numerators[i.val]!
    let offset := 6 * j.val + 2 * k.val
    ⟨row[offset]!, row[offset+1]!⟩
  pairs i :=
    let row := pairs[i.val]!
    let second := row[1]!
    ⟨Fin.ofNat 18 row[0]!.toNat, if second < 0 then none else some (Fin.ofNat 18 second.toNat)⟩

theorem unitaryNumerators : table.hasScaledUnitaryNumerators 2 := by native_decide
theorem distinctCosets : table.noDuplicateCosets 2 := by native_decide
theorem matchedConjugates : table.conjugationMatches 2 := by native_decide
theorem exhaustivePairing : table.pairingEnumerates := by native_decide

#print axioms unitaryNumerators
#print axioms distinctCosets
#print axioms matchedConjugates
#print axioms exhaustivePairing

end K124.UnitaryNeighbors.Probe2
