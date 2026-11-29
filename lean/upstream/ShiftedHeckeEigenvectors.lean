import EigenvalueDeterminant

namespace K124

/-- An integral shifted matrix preserves an eigenvector of its matrix pencil. -/
theorem shiftedMatrixPencilEigenvector {n : ℕ} {F : Type*} [Field F]
    (A E : Matrix (Fin n) (Fin n) ℤ) (s : ℤ) (a : F) (v : Fin n → F)
    (h : (A.map fun z => (z : F)).mulVec v = a • (E.map fun z => (z : F)).mulVec v) :
    ((A - s • E).map fun z => (z : F)).mulVec v =
      (a - (s : F)) • (E.map fun z => (z : F)).mulVec v := by
  let f := Int.castRingHom F
  have hm : (A - s • E).map f = A.map f - (s : F) • E.map f := by
    ext i j
    change f (A i j - s * E i j) = f (A i j) - (s : F) * f (E i j)
    rw [map_sub, map_mul]
    rfl
  change ((A - s • E).map f).mulVec v = _
  rw [hm, Matrix.sub_mulVec, Matrix.smul_mulVec]
  change (A.map fun z => (z : F)).mulVec v -
    (s : F) • (E.map fun z => (z : F)).mulVec v = _
  rw [h, sub_smul]

/-- The squared Hecke operator shifted by an integer has eigenvalue a²−s. -/
theorem shiftedHeckeSquareEigenvector {n : ℕ} {F : Type*} [Field F]
    (T : Matrix (Fin n) (Fin n) ℤ) (s : ℤ) (a : F) (v : Fin n → F)
    (h : (T.map fun z => (z : F)).mulVec v = a • v) :
    ((T ^ 2 - s • (1 : Matrix (Fin n) (Fin n) ℤ)).map fun z => (z : F)).mulVec v =
      (a ^ 2 - (s : F)) • v := by
  classical
  let f := Int.castRingHom F
  let B := T.map f
  change B.mulVec v = a • v at h
  have hsq : ((T ^ 2).map f).mulVec v = a ^ 2 • v := by
    rw [pow_two, Matrix.map_mul]
    change (B * B).mulVec v = _
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul, ← pow_two]
  have hI : ((1 : Matrix (Fin n) (Fin n) ℤ).map fun z => (z : F)) =
      (1 : Matrix (Fin n) (Fin n) F) := Matrix.map_one _ Int.cast_zero Int.cast_one
  have hpair :
      ((T ^ 2).map fun z => (z : F)).mulVec v =
        a ^ 2 • ((1 : Matrix (Fin n) (Fin n) ℤ).map fun z => (z : F)).mulVec v := by
    rw [hI, Matrix.one_mulVec]
    exact hsq
  have hresult := shiftedMatrixPencilEigenvector (T ^ 2) 1 s (a ^ 2) v hpair
  rwa [hI, Matrix.one_mulVec] at hresult

/-- A prime avoided by an integral shifted determinant is avoided by every
compatible small-eigenvalue test on the unshifted Hecke matrix. -/
theorem shiftedHeckeEigenvalueNormLowerBound {n ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type*} [NormedField F] [IsUltrametricDist F]
    (hcastNorm : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖)
    (T : Matrix (Fin n) (Fin n) ℤ) (s : ℤ) (a : F) (v : Fin n → F)
    (hv : v ≠ 0) (hEig : (T.map fun z => (z : F)).mulVec v = a • v)
    (hNotDvd : ¬ (ℓ : ℤ) ∣ (T ^ 2 - s • 1).det) :
    1 ≤ ‖a ^ 2 - (s : F)‖ := by
  by_contra h
  exact hNotDvd (determinantDvdOfSmallEigenvalue hcastNorm _ _ v hv
    (shiftedHeckeSquareEigenvector T s a v hEig) (lt_of_not_ge h))

#print axioms shiftedMatrixPencilEigenvector
#print axioms shiftedHeckeSquareEigenvector
#print axioms shiftedHeckeEigenvalueNormLowerBound

end K124
