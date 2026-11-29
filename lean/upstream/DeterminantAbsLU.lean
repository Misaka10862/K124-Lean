import Mathlib.LinearAlgebra.Matrix.Block

namespace K124

/-- The exact determinant magnitude of a row-permuted triangular factorization. -/
theorem determinantAbsOfLU {n : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A L U : Matrix (Fin n) (Fin n) R) (p : Equiv.Perm (Fin n))
    (hLU : A.submatrix p id = L * U)
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) :
    |A.det| = |(∏ i, L i i) * (∏ i, U i i)| := by
  calc
    |A.det| = |(A.submatrix p id).det| :=
      (Matrix.abs_det_submatrix_equiv_equiv p (Equiv.refl _) A).symm
    _ = _ := by
      rw [hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL,
        Matrix.det_of_isUpperTriangular hU]

#print axioms determinantAbsOfLU

end K124
