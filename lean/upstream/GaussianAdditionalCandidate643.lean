import GaussianPairData
import GaussianClassicalTraceExclusion
import VerifiedRowDeterminantFast
import Mathlib.Algebra.Field.ZMod

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace K124

open FastRowDeterminant

local instance : Fact (Nat.Prime 643) := ⟨by native_decide⟩

theorem gaussianUnitaryDetResidue643 :
    (GaussianPair.original.map fun z => (z : ZMod 643)).det = 597 := by
  have h : determinantByReduction (ofMatrix (GaussianPair.original.map fun z => (z : ZMod 643))) =
      some (597 : ZMod 643) := by native_decide
  simpa only [asMatrixOfMatrix] using determinantByReductionSound _ _ h

theorem gaussianC4DetResidue643 :
    (GaussianC4HeckeCertificate.original.map fun z => (z : ZMod 643)).det = 92 := by
  have h : determinantByReduction (ofMatrix (GaussianC4HeckeCertificate.original.map fun z => (z : ZMod 643))) =
      some (92 : ZMod 643) := by native_decide
  simpa only [asMatrixOfMatrix] using determinantByReductionSound _ _ h

theorem gaussianC8DetResidue643 :
    (GaussianC8HeckeCertificate.original.map fun z => (z : ZMod 643)).det = 562 := by
  have h : determinantByReduction (ofMatrix (GaussianC8HeckeCertificate.original.map fun z => (z : ZMod 643))) =
      some (562 : ZMod 643) := by native_decide
  simpa only [asMatrixOfMatrix] using determinantByReductionSound _ _ h

theorem gaussianJplusDetResidue643 :
    (GaussianJplusHeckeCertificate.original.map fun z => (z : ZMod 643)).det = 139 := by
  have h : determinantByReduction (ofMatrix (GaussianJplusHeckeCertificate.original.map fun z => (z : ZMod 643))) =
      some (139 : ZMod 643) := by native_decide
  simpa only [asMatrixOfMatrix] using determinantByReductionSound _ _ h

theorem gaussianJminusDetResidue643 :
    (GaussianJminusHeckeCertificate.original.map fun z => (z : ZMod 643)).det = 243 := by
  have h : determinantByReduction (ofMatrix (GaussianJminusHeckeCertificate.original.map fun z => (z : ZMod 643))) =
      some (243 : ZMod 643) := by native_decide
  simpa only [asMatrixOfMatrix] using determinantByReductionSound _ _ h

#print axioms gaussianUnitaryDetResidue643

end K124
