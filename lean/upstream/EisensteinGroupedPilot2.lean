import GroupedDeterminantResidues
import EisensteinUnitaryCRT2

namespace K124.EisensteinUnitaryCRT2

theorem groupedPilot300 :
    ∀ record ∈ (records.drop 4800).take 16,
      (shifted.map fun z => (z : ZMod record.1)).det = (expected : ZMod record.1) :=
  groupedCheckCoversBatch shifted expected _ (by native_decide)

#print axioms groupedPilot300

end K124.EisensteinUnitaryCRT2
