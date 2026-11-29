import EisensteinUnitaryFastCRT2
import GroupedDeterminantFallback

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace K124.EisensteinUnitaryCRT2

open private checkedPrimes checkedColumnBound checkedValueBound checkedModulusSize
  checkedExpectedResidues from EisensteinUnitaryCRT2

theorem determinantFromPrimeCastResidues
    (h : ∀ r ∈ records, (shifted.map fun z => (z : ZMod r.1)).det = (expected : ZMod r.1)) :
    shifted.det = expected := by
  apply determinantEqOfCheckedPrimeResidues shifted moduli columnBound expected _
    checkedColumnBound checkedValueBound checkedModulusSize _
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact of_decide_eq_true (List.all_eq_true.mp checkedPrimes r hr)
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact h r hr

theorem fastResidueBatchCovers (start count : ℕ)
    (h : (((records.drop start).take count).all verifyFastResidue) = true) :
    ∀ r ∈ (records.drop start).take count,
      (shifted.map fun z => (z : ZMod r.1)).det = (expected : ZMod r.1) := by
  intro r hr
  have hRecord : r ∈ records := List.mem_of_mem_drop (List.mem_of_mem_take hr)
  exact (verifyFastResidueSound r (List.all_eq_true.mp h r hr)).trans
    (of_decide_eq_true (List.all_eq_true.mp checkedExpectedResidues r hRecord))

theorem castResiduesOfTakeDrop (rs : List (ℕ × ℕ)) (k : ℕ)
    (takeOk : ∀ r ∈ rs.take k, (shifted.map fun z => (z : ZMod r.1)).det = (expected : ZMod r.1))
    (dropOk : ∀ r ∈ rs.drop k, (shifted.map fun z => (z : ZMod r.1)).det = (expected : ZMod r.1)) :
    ∀ r ∈ rs, (shifted.map fun z => (z : ZMod r.1)).det = (expected : ZMod r.1) := by
  intro r hr
  rw [← List.take_append_drop k rs, List.mem_append] at hr
  exact hr.elim (takeOk r) (dropOk r)

#print axioms determinantFromPrimeCastResidues

end K124.EisensteinUnitaryCRT2
