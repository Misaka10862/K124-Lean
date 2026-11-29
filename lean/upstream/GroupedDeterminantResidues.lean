import VerifiedGroupedRowDeterminant
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.ZMod.Basic

namespace K124

open GroupedRowDeterminant

/-- Compute a determinant modulo several coprime factors in one reduction.
The pivot search prefers units of the residue ring. -/
def checkGroupedDeterminant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (d : ℤ) : Bool :=
  decide (determinantByReduction (fun x : ZMod m => x.val.gcd m == 1)
    (ofMatrix (A.map fun z => (z : ZMod m))) = some (d : ZMod m))

/-- A checked composite residue implies the determinant congruence
at every factor, in particular every prime assigned to that batch. -/
theorem determinantResidueOfGroupedCheck {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (d : ℤ) (m p : ℕ) (hp : p ∣ m) (h : checkGroupedDeterminant A m d = true) :
    (A.map fun z => (z : ZMod p)).det = (d : ZMod p) := by
  have hproved := determinantByReductionSound
    (fun x : ZMod m => x.val.gcd m == 1) (ofMatrix (A.map fun z => (z : ZMod m)))
    (d : ZMod m) (of_decide_eq_true h)
  rw [asMatrixOfMatrix, ← Int.cast_det] at hproved
  have hz : ((A.det - d : ℤ) : ZMod m) = 0 := by
    rw [Int.cast_sub, hproved, sub_self]
  have hm : (m : ℤ) ∣ A.det - d := (CharP.intCast_eq_zero_iff (ZMod m) m _).mp hz
  have hp' : (p : ℤ) ∣ A.det - d := dvd_trans (Int.natCast_dvd_natCast.mpr hp) hm
  have hz' := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hp'
  rw [Int.cast_sub, sub_eq_zero, Int.cast_det] at hz'
  exact hz'

theorem groupedCheckCoversBatch {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (d : ℤ) (records : List (ℕ × ℕ))
    (h : checkGroupedDeterminant A (records.map Prod.fst).prod d = true) :
    ∀ record ∈ records,
      (A.map fun z => (z : ZMod record.1)).det = (d : ZMod record.1) := by
  intro record hr
  exact determinantResidueOfGroupedCheck A d _ _
    (List.dvd_prod (List.mem_map_of_mem hr)) h

#print axioms groupedCheckCoversBatch

end K124
