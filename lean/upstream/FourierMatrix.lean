import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

namespace K124

open scoped BigOperators

def firstFourierRows {d : ℕ} (basis : ℕ → Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => basis (i.val + 1) j

def heckeCoefficient {R : Type*} [Ring R] (q k : ℕ) (χ : R) (c : ℕ → R) (n : ℕ) : R :=
  c (q * n) + χ * (q : R) ^ k * (if q ∣ n then c (n / q) else 0)

def heckeFourierRows {d : ℕ} (q k : ℕ) (χ : ℤ) (basis : ℕ → Fin d → ℤ) :
    Matrix (Fin d) (Fin d) ℤ :=
  fun i j => heckeCoefficient q k χ (fun n => basis n j) (i.val + 1)

def evaluateFourier {d : ℕ} {F : Type*} [Field F]
    (basis : ℕ → Fin d → ℤ) (v : Fin d → F) (n : ℕ) : F :=
  ∑ j : Fin d, (basis n j : F) * v j

theorem firstFourierRowsDetOne {d : ℕ} (basis : ℕ → Fin d → ℤ)
    (hBelow : ∀ i j : Fin d, i < j → basis (i.val + 1) j = 0)
    (hDiag : ∀ i : Fin d, basis (i.val + 1) i = 1) :
    (firstFourierRows basis).det = 1 := by
  have h : (firstFourierRows basis).IsLowerTriangular := by
    intro i j hij
    exact hBelow i j hij
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp only [firstFourierRows, hDiag, Finset.prod_const_one]

private theorem heckeRowsMulVec {d : ℕ} {F : Type*} [Field F]
    (q k : ℕ) (χ : ℤ) (basis : ℕ → Fin d → ℤ) (v : Fin d → F) (i : Fin d) :
    ((heckeFourierRows q k χ basis).map fun x => (x : F)).mulVec v i =
      heckeCoefficient q k (χ : F) (evaluateFourier basis v) (i.val + 1) := by
  by_cases h : q ∣ i.val + 1
  · simp [Matrix.mulVec, dotProduct, heckeFourierRows, heckeCoefficient, evaluateFourier,
      h, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  · simp [Matrix.mulVec, dotProduct, heckeFourierRows, heckeCoefficient, evaluateFourier, h]

/-- An eigenform whose coefficients lie in the displayed Fourier span
gives an eigenvector of the corresponding integral Hecke matrix. -/
theorem eigenvectorOfFourierSpan {d : ℕ} {F : Type*} [Field F]
    (q k : ℕ) (χ : ℤ) (hq : 0 < q) (hd : 0 < d)
    (basis : ℕ → Fin d → ℤ) (T : Matrix (Fin d) (Fin d) ℤ)
    (hDet : (firstFourierRows basis).det = 1)
    (hRows : firstFourierRows basis * T = heckeFourierRows q k χ basis)
    (c : ℕ → F) (a : F) (hOne : c 1 = 1)
    (hEig : ∀ i : Fin d, heckeCoefficient q k (χ : F) c (i.val + 1) = a * c (i.val + 1))
    (hSpan : ∃ v : Fin d → F, ∀ n ≤ q * d, c n = evaluateFourier basis v n) :
    ∃ v : Fin d → F, v ≠ 0 ∧ (T.map fun x => (x : F)).mulVec v = a • v := by
  obtain ⟨v, hv⟩ := hSpan
  have hBound : d ≤ q * d := by
    calc
      d = 1 * d := (Nat.one_mul d).symm
      _ ≤ q * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hq)
  have hvne : v ≠ 0 := by
    intro hzero
    have h := hv 1 (le_trans (Nat.succ_le_of_lt hd) hBound)
    rw [hOne, hzero] at h
    simp [evaluateFourier] at h
  refine ⟨v, hvne, ?_⟩
  let f := Int.castRingHom F
  let E := (firstFourierRows basis).map f
  have hUnit : IsUnit E := by
    apply (Matrix.isUnit_iff_isUnit_det E).2
    change IsUnit ((firstFourierRows basis).map fun x => (x : F)).det
    rw [← Int.cast_det, hDet, Int.cast_one]
    exact isUnit_one
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hUnit)
  change E.mulVec ((T.map f).mulVec v) = E.mulVec (a • v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul]
  have hMap : E * T.map f = (heckeFourierRows q k χ basis).map f := by
    change (firstFourierRows basis).map f * T.map f = _
    rw [← Matrix.map_mul, hRows]
  rw [hMap]
  funext i
  change ((heckeFourierRows q k χ basis).map fun x => (x : F)).mulVec v i = _
  rw [heckeRowsMulVec]
  change heckeCoefficient q k (χ : F) (evaluateFourier basis v) (i.val + 1) =
    a * evaluateFourier basis v (i.val + 1)
  have hi : i.val + 1 ≤ d := Nat.succ_le_of_lt i.isLt
  rw [← hv (i.val + 1) (hi.trans hBound), ← hEig i]
  unfold heckeCoefficient
  rw [← hv (q * (i.val + 1)) (Nat.mul_le_mul_left q hi),
    ← hv ((i.val + 1) / q) ((Nat.div_le_self _ _).trans (hi.trans hBound))]

#print axioms eigenvectorOfFourierSpan

end K124
