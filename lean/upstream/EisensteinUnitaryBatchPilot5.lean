import EisensteinUnitaryCRT5

namespace K124.EisensteinUnitaryCRT5

theorem firstFourMatrixResidues :
    ((records.take 4).all verifyResidue) = true := by native_decide

#print axioms firstFourMatrixResidues

end K124.EisensteinUnitaryCRT5
