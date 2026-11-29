import EisensteinUnitaryCRT2
import VerifiedRowDeterminantFast

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace K124.EisensteinUnitaryCRT2

open private checkedPrimes checkedColumnBound checkedValueBound checkedModulusSize
  checkedExpectedResidues from EisensteinUnitaryCRT2

def verifyFastResidue (r : ℕ × ℕ) : Bool :=
  if h : r.1.Prime then
    letI : Fact r.1.Prime := ⟨h⟩
    decide (FastRowDeterminant.determinantByReduction
      (FastRowDeterminant.ofMatrix (shifted.map fun z => (z : ZMod r.1))) = some (r.2 : ZMod r.1))
  else false

theorem verifyFastResidueSound (r : ℕ × ℕ) (h : verifyFastResidue r = true) :
    (shifted.map fun z => (z : ZMod r.1)).det = (r.2 : ZMod r.1) := by
  by_cases hprime : r.1.Prime
  · let : Fact r.1.Prime := ⟨hprime⟩
    unfold verifyFastResidue at h
    rw [dif_pos hprime] at h
    have hv := FastRowDeterminant.determinantByReductionSound _ _ (of_decide_eq_true h)
    simpa only [FastRowDeterminant.asMatrixOfMatrix] using hv
  · simp [verifyFastResidue, hprime] at h

theorem determinantFromFastResidues
    (h : ∀ r ∈ records, verifyFastResidue r = true) : shifted.det = expected := by
  apply determinantEqOfCheckedPrimeResidues shifted moduli columnBound expected _
    checkedColumnBound checkedValueBound checkedModulusSize _
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact of_decide_eq_true (List.all_eq_true.mp checkedPrimes r hr)
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact (verifyFastResidueSound r (h r hr)).trans
      (of_decide_eq_true (List.all_eq_true.mp checkedExpectedResidues r hr))

#print axioms determinantFromFastResidues

end K124.EisensteinUnitaryCRT2
