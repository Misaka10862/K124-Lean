import GaussianPairData
import GaussianClassicalTraceExclusion
import VerifiedRowDeterminantFast
import Mathlib.Algebra.Field.ZMod

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace K124

open FastRowDeterminant

local instance : Fact (Nat.Prime 277036009) := ⟨by native_decide⟩

theorem gaussianUnitaryDetResidue277036009 :
    (GaussianPair.original.map fun z => (z : ZMod 277036009)).det = 18888996 := by
  have h : determinantByReduction (ofMatrix (GaussianPair.original.map fun z => (z : ZMod 277036009))) =
      some (18888996 : ZMod 277036009) := by native_decide
  simpa only [asMatrixOfMatrix] using determinantByReductionSound _ _ h

theorem gaussianC4DetResidue277036009 :
    (GaussianC4HeckeCertificate.original.map fun z => (z : ZMod 277036009)).det = 139342335 := by
  have h : determinantByReduction (ofMatrix (GaussianC4HeckeCertificate.original.map fun z => (z : ZMod 277036009))) =
      some (139342335 : ZMod 277036009) := by native_decide
  simpa only [asMatrixOfMatrix] using determinantByReductionSound _ _ h

theorem gaussianC8DetResidue277036009 :
    (GaussianC8HeckeCertificate.original.map fun z => (z : ZMod 277036009)).det = 250036615 := by
  have h : determinantByReduction (ofMatrix (GaussianC8HeckeCertificate.original.map fun z => (z : ZMod 277036009))) =
      some (250036615 : ZMod 277036009) := by native_decide
  simpa only [asMatrixOfMatrix] using determinantByReductionSound _ _ h

theorem gaussianJplusDetResidue277036009 :
    (GaussianJplusHeckeCertificate.original.map fun z => (z : ZMod 277036009)).det = 261615960 := by
  have h : determinantByReduction (ofMatrix (GaussianJplusHeckeCertificate.original.map fun z => (z : ZMod 277036009))) =
      some (261615960 : ZMod 277036009) := by native_decide
  simpa only [asMatrixOfMatrix] using determinantByReductionSound _ _ h

theorem gaussianJminusDetResidue277036009 :
    (GaussianJminusHeckeCertificate.original.map fun z => (z : ZMod 277036009)).det = 166366521 := by
  have h : determinantByReduction (ofMatrix (GaussianJminusHeckeCertificate.original.map fun z => (z : ZMod 277036009))) =
      some (166366521 : ZMod 277036009) := by native_decide
  simpa only [asMatrixOfMatrix] using determinantByReductionSound _ _ h

#print axioms gaussianUnitaryDetResidue277036009

end K124
