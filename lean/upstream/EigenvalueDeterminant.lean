import ProbeDeterminant
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace K124

/-- Over a nonarchimedean normed extension, the norm of an integer
determinant is at most the norm of any of its generalized eigenvalues for an integral matrix pencil. -/
theorem determinantNormLeGeneralizedEigenvalueNorm {n : ℕ} {F : Type*} [NormedField F]
    [IsUltrametricDist F] (hint : ∀ r : ℤ, ‖(r : F)‖ ≤ 1)
    (A E : Matrix (Fin n) (Fin n) ℤ) (μ : F) (v : Fin n → F) (hv : v ≠ 0)
    (hEig : (A.map fun r => (r : F)).mulVec v = μ • (E.map fun r => (r : F)).mulVec v) :
    ‖(A.det : F)‖ ≤ ‖μ‖ := by
  classical
  let f := Int.castRingHom F
  let B := A.map f
  let D := A.adjugate.map f
  let C := (A.adjugate * E).map f
  change B.mulVec v = μ • (E.map f).mulVec v at hEig
  have hDA : D * B = (A.det : F) • (1 : Matrix (Fin n) (Fin n) F) := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M.map f) (Matrix.adjugate_mul A)
    rw [Matrix.map_mul] at h
    change D * B = _ at h
    rw [h]
    ext i j
    change f ((A.det • (1 : Matrix (Fin n) (Fin n) ℤ)) i j) =
      ((A.det : F) • (1 : Matrix (Fin n) (Fin n) F)) i j
    rw [Matrix.smul_apply, Matrix.smul_apply]
    change f (A.det * (1 : Matrix (Fin n) (Fin n) ℤ) i j) =
      (A.det : F) * (1 : Matrix (Fin n) (Fin n) F) i j
    rw [map_mul]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, f]
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    apply hv
    funext j
    exact of_not_not (fun hj => h ⟨j, hj⟩)
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) huniv
  have hipos : 0 < ‖v i‖ := (norm_pos_iff.mpr hj).trans_le (hi j (Finset.mem_univ j))
  have hCnorm : ‖C.mulVec v i‖ ≤ ‖v i‖ := by
    change ‖∑ k, C i k * v k‖ ≤ ‖v i‖
    obtain ⟨k, hk, hterm⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      huniv (fun k => C i k * v k)
    refine hterm.trans ?_
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖v k‖ := mul_le_mul_of_nonneg_right (hint ((A.adjugate * E) i k)) (norm_nonneg _)
      _ ≤ ‖v i‖ := by simpa using hi k hk
  have hsc : (A.det : F) • v = μ • C.mulVec v := by
    calc
      _ = (D * B).mulVec v := by rw [hDA, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = μ • ((D * (E.map f)).mulVec v) := by
        rw [← Matrix.mulVec_mulVec, hEig, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = _ := by rw [← Matrix.map_mul]
  have hnorm := congrArg (fun w : Fin n → F => ‖w i‖) hsc
  change ‖(A.det : F) * v i‖ = ‖μ * C.mulVec v i‖ at hnorm
  rw [norm_mul, norm_mul] at hnorm
  apply le_of_mul_le_mul_right _ hipos
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left hCnorm (norm_nonneg _)

/-- The ordinary eigenvalue bound is the pencil bound with the identity matrix. -/
theorem determinantNormLeEigenvalueNorm {n : ℕ} {F : Type*} [NormedField F]
    [IsUltrametricDist F] (hint : ∀ r : ℤ, ‖(r : F)‖ ≤ 1)
    (A : Matrix (Fin n) (Fin n) ℤ) (μ : F) (v : Fin n → F) (hv : v ≠ 0)
    (hEig : (A.map fun r => (r : F)).mulVec v = μ • v) :
    ‖(A.det : F)‖ ≤ ‖μ‖ := by
  classical
  apply determinantNormLeGeneralizedEigenvalueNorm hint A 1 μ v hv
  have hE : ((1 : Matrix (Fin n) (Fin n) ℤ).map fun r => (r : F)) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hE, Matrix.one_mulVec]
  exact hEig

/-- A small eigenvalue over a norm-preserving extension of Q_ℓ forces ℓ
to divide the integer determinant. -/
theorem determinantDvdOfSmallEigenvalue {n ℓ : ℕ} [Fact ℓ.Prime] {F : Type*}
    [NormedField F] [IsUltrametricDist F]
    (hcastNorm : ∀ r : ℤ, ‖(r : F)‖ = ‖(r : ℚ_[ℓ])‖)
    (A : Matrix (Fin n) (Fin n) ℤ) (μ : F) (v : Fin n → F) (hv : v ≠ 0)
    (hEig : (A.map fun r => (r : F)).mulVec v = μ • v) (hsmall : ‖μ‖ < 1) :
    (ℓ : ℤ) ∣ A.det := by
  have hnorm : ‖(A.det : F)‖ < 1 :=
    (determinantNormLeEigenvalueNorm (fun r => (hcastNorm r).trans_le
      (Padic.norm_int_le_one r)) A μ v hv hEig).trans_lt hsmall
  rw [hcastNorm] at hnorm
  exact Padic.norm_intCast_lt_one_iff.mp hnorm

/-- The certified Gaussian determinant bounds the norm of each generalized
eigenvalue of its pencil at a prime dividing the candidate. This applies to
the integral test matrix uE − B against the evaluation matrix E. -/
theorem gaussianPencilEigenvalueNormLowerBound {n ℓ r : ℕ} [Fact ℓ.Prime] {F : Type*}
    [NormedField F] [IsUltrametricDist F]
    (hcastNorm : ∀ z : ℤ, ‖(z : F)‖ = ‖(z : ℚ_[ℓ])‖)
    (hH : ℓ ∣ candidate) (hr : r ∈ gaussianResidues)
    (A E : Matrix (Fin n) (Fin n) ℤ) (hresidue : A.det % (candidate : ℤ) = (r : ℤ))
    (μ : F) (v : Fin n → F) (hv : v ≠ 0)
    (hEig : (A.map fun z => (z : F)).mulVec v = μ • (E.map fun z => (z : F)).mulVec v) :
    1 ≤ ‖μ‖ := by
  have h := determinantNormLeGeneralizedEigenvalueNorm
    (fun z => (hcastNorm z).trans_le (Padic.norm_int_le_one z)) A E μ v hv hEig
  rw [hcastNorm, gaussianDeterminantNormOne hH hr hresidue] at h
  exact h

#print axioms determinantNormLeGeneralizedEigenvalueNorm
#print axioms determinantNormLeEigenvalueNorm
#print axioms determinantDvdOfSmallEigenvalue
#print axioms gaussianPencilEigenvalueNormLowerBound

end K124
