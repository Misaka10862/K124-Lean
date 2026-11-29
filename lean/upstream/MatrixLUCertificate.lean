import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic

namespace K124

private theorem unitDiagonalProduct {n : ℕ} {R : Type*} [CommRing R]
    (d : Fin n → R) (hd : ∀ i, IsUnit (d i)) : IsUnit (∏ i, d i) := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hd i).mul ih

/-- A row permutation followed by a lower and an upper triangular
factorization with unit pivots certifies invertibility over a commutative
ring. In particular the modulus need not be prime. -/
theorem unitDeterminantOfLU {n : ℕ} {R : Type*} [CommRing R]
    (A L U : Matrix (Fin n) (Fin n) R) (p : Equiv.Perm (Fin n))
    (hLU : A.submatrix p id = L * U)
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hDiagL : ∀ i, IsUnit (L i i)) (hDiagU : ∀ i, IsUnit (U i i)) :
    IsUnit A.det := by
  have hdetL : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact unitDiagonalProduct _ hDiagL
  have hdetU : IsUnit U.det := by
    rw [Matrix.det_of_isUpperTriangular hU]
    exact unitDiagonalProduct _ hDiagU
  have hdet : IsUnit (A.submatrix p id).det := by
    rw [hLU, Matrix.det_mul]
    exact hdetL.mul hdetU
  rw [Matrix.det_permute] at hdet
  rw [isUnit_iff_exists_inv] at hdet ⊢
  obtain ⟨x, hx⟩ := hdet
  refine ⟨(Equiv.Perm.sign p : R) * x, ?_⟩
  calc
    _ = ((Equiv.Perm.sign p : R) * A.det) * x := by ac_rfl
    _ = 1 := hx

#print axioms unitDeterminantOfLU

end K124
