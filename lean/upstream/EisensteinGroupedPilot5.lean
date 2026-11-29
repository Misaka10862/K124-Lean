import GroupedDeterminantResidues
import EisensteinUnitaryCRT5

namespace K124.EisensteinUnitaryCRT5

theorem groupedPilot400 :
    ∀ record ∈ (records.drop 6400).take 16,
      (shifted.map fun z => (z : ZMod record.1)).det = (expected : ZMod record.1) :=
  groupedCheckCoversBatch shifted expected _ (by native_decide)

#print axioms groupedPilot400

end K124.EisensteinUnitaryCRT5
