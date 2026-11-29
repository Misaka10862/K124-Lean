import EisensteinUnitaryFastCRT2

namespace K124.EisensteinUnitaryCRT2

theorem firstFastChecks :
    ((records.take 4).all verifyFastResidue) = true := by native_decide

#print axioms firstFastChecks

end K124.EisensteinUnitaryCRT2
