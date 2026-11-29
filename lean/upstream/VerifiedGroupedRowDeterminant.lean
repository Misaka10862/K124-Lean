import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.List.FinRange
import Init.Data.Vector.OfFn

namespace K124.GroupedRowDeterminant

open scoped BigOperators

abbrev Storage (n : ℕ) (F : Type*) := Vector (Vector F n) n

@[inline] def asMatrix {n : ℕ} {F : Type*} (A : Storage n F) : Matrix (Fin n) (Fin n) F :=
  fun i j => (A[i.val])[j.val]

def ofMatrix {n : ℕ} {F : Type*} (A : Matrix (Fin n) (Fin n) F) : Storage n F :=
  Vector.ofFn fun i => Vector.ofFn fun j => A i j

@[simp] theorem asMatrixOfMatrix {n : ℕ} {F : Type*} (A : Matrix (Fin n) (Fin n) F) :
    asMatrix (ofMatrix A) = A := by
  ext i j
  simp [asMatrix, ofMatrix]

section Elimination

variable {n : ℕ} {F : Type*} [CommRing F] [Inv F] [DecidableEq F]

private def pivot (canPivot : F → Bool) (A : Storage n F) (k : Fin n) : Fin n :=
  if canPivot (asMatrix A k k) then k
  else ((List.finRange n).find? fun r => decide (k ≤ r) && canPivot (asMatrix A r k)).getD k

private def swapRows (A : Storage n F) (k r : Fin n) : Storage n F :=
  if k = r then A else Vector.ofFn fun i => A[((Equiv.swap k r) i).val]

private def swapSign (k r : Fin n) : F :=
  if k = r then 1 else -1

omit [Inv F] [DecidableEq F] in
private theorem determinantBeforeSwap (A : Storage n F) (k r : Fin n) :
    (asMatrix A).det = swapSign k r * (asMatrix (swapRows A k r)).det := by
  by_cases h : k = r
  · simp [swapRows, swapSign, h]
  · have hs : asMatrix (swapRows A k r) = (asMatrix A).submatrix (Equiv.swap k r) id := by
      ext i j
      simp [swapRows, h, asMatrix, Matrix.submatrix_apply]
    rw [hs, Matrix.det_permute, Equiv.Perm.sign_swap h]
    simp [swapSign, h]

private def zeroPrefix (A : Storage n F) (k : Fin n) : Bool :=
  (List.finRange n).all fun j => if j < k then decide (asMatrix A k j = 0) else true

omit [Inv F] in
private theorem zeroPrefixSound (A : Storage n F) (k j : Fin n)
    (h : zeroPrefix A k = true) (hjk : j < k) : asMatrix A k j = 0 := by
  have hj := (List.all_eq_true.mp h) j (by simp)
  exact of_decide_eq_true (by simpa only [hjk, if_true] using hj)

private def eliminateColumn (A : Storage n F) (k : Fin n) : Storage n F :=
  let pivotRow := A[k.val]
  let pivotValue := pivotRow[k.val]
  let invPivot := pivotValue⁻¹
  let clear := zeroPrefix A k
  Vector.ofFn fun i =>
    let row := A[i.val]
    if k < i then
      let coefficient := -(row[k.val] * invPivot)
      if row[k.val] = 0 ∨ pivotValue = 0 then row
      else Vector.ofFn fun j =>
        if clear = true ∧ j < k then row[j.val]
        else row[j.val] + coefficient * pivotRow[j.val]
    else row

private theorem eliminateColumnDeterminant (A : Storage n F) (k : Fin n) :
    (asMatrix (eliminateColumn A k)).det = (asMatrix A).det := by
  let c (i : Fin n) : F :=
    if k < i then
      if asMatrix A i k = 0 ∨ asMatrix A k k = 0 then 0
      else -(asMatrix A i k * (asMatrix A k k)⁻¹)
    else 0
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const c k
  · simp [c]
  · intro i j
    by_cases hi : k < i
    · by_cases hzero : (A[i.val])[k.val] = 0 ∨ (A[k.val])[k.val] = 0
      · simp [asMatrix, eliminateColumn, c, hi, hzero]
      · by_cases hskip : zeroPrefix A k = true ∧ j < k
        · have hz : (A[k.val])[j.val] = 0 := zeroPrefixSound A k j hskip.1 hskip.2
          simp [asMatrix, eliminateColumn, c, hi, hzero, hskip, hz]
        · simp [asMatrix, eliminateColumn, c, hi, hzero, hskip]
    · simp [asMatrix, eliminateColumn, c, hi]

private def reduceRows (canPivot : F → Bool) (A : Storage n F) : List (Fin n) → F × Storage n F
  | [] => (1, A)
  | k :: ks =>
      let r := pivot canPivot A k
      let B := eliminateColumn (swapRows A k r) k
      let result := reduceRows canPivot B ks
      (swapSign k r * result.1, result.2)

private theorem determinantAfterReduction (canPivot : F → Bool) (A : Storage n F) (steps : List (Fin n)) :
    (asMatrix A).det = (reduceRows canPivot A steps).1 * (asMatrix (reduceRows canPivot A steps).2).det := by
  induction steps generalizing A with
  | nil => simp [reduceRows]
  | cons k ks ih =>
      let r := pivot canPivot A k
      let B := swapRows A k r
      let C := eliminateColumn B k
      calc
        (asMatrix A).det = swapSign k r * (asMatrix B).det := determinantBeforeSwap _ _ _
        _ = swapSign k r * (asMatrix C).det := by rw [eliminateColumnDeterminant B k]
        _ = swapSign k r * ((reduceRows canPivot C ks).1 * (asMatrix (reduceRows canPivot C ks).2).det) := by
          rw [ih C]
        _ = _ := by simp [reduceRows, r, B, C, mul_assoc]

private def checkUpper (B : Matrix (Fin n) (Fin n) F) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j => if j < i then decide (B i j = 0) else true

omit [Inv F] in
private theorem upperOfCheck (B : Matrix (Fin n) (Fin n) F)
    (h : checkUpper B = true) : B.IsUpperTriangular := by
  intro i j hji
  change j < i at hji
  have hi := (List.all_eq_true.mp h) i (by simp)
  have hj := (List.all_eq_true.mp hi) j (by simp)
  exact of_decide_eq_true (by simpa only [hji, if_true] using hj)

/-- Row operations over a commutative ring, followed by a check of all
entries below the diagonal. Inversion only supplies a proposed coefficient
for a row operation. Soundness does not require an inversion law. -/
def determinantByReduction (canPivot : F → Bool) (A : Storage n F) : Option F :=
  let result := reduceRows canPivot A (List.finRange n)
  let B := asMatrix result.2
  if checkUpper B then
    some (result.1 * ∏ i, B i i)
  else none

/-- A successful computation returns the determinant of the actual input matrix. -/
theorem determinantByReductionSound (canPivot : F → Bool) (A : Storage n F) (d : F)
    (h : determinantByReduction canPivot A = some d) : (asMatrix A).det = d := by
  let result := reduceRows canPivot A (List.finRange n)
  let B := asMatrix result.2
  have hd : (asMatrix A).det = result.1 * B.det :=
    determinantAfterReduction canPivot A (List.finRange n)
  by_cases hu : checkUpper B = true
  · have hUpper : B.IsUpperTriangular := upperOfCheck B hu
    rw [Matrix.det_of_isUpperTriangular hUpper] at hd
    rw [show determinantByReduction canPivot A = some (result.1 * ∏ i, B i i) by
      unfold determinantByReduction
      exact if_pos hu] at h
    exact hd.trans (Option.some.inj h)
  · have hNone : determinantByReduction canPivot A = none := by
      unfold determinantByReduction
      exact if_neg hu
    rw [hNone] at h
    cases h

end Elimination

#print axioms determinantByReductionSound

end K124.GroupedRowDeterminant
