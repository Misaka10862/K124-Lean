import ComplexIntegerPowerUnitVector
import QuadraticIntegralHermitianNorm
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

namespace K124

open NumberField InfinitePlace Module Matrix WithLp MeasureTheory
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

/-- A positive definite complex matrix of determinant one admits a norm model by a
complex-linear equivalence whose determinant has squared absolute value one. -/
theorem complexHermitianDetOneNormModel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hPos : G.PosDef) (hDet : G.det = 1) :
    ∃ A : EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ ι,
      Complex.normSq (LinearMap.det A.toLinearMap) = 1 ∧
      ∀ x : ι → ℂ, ‖A (toLp 2 x)‖ ^ (2 : ℕ) = (star x ⬝ᵥ (G *ᵥ x)).re := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hPos.posSemidef.nonneg
  have hBDet : Complex.normSq B.det = 1 := by
    have h := congrArg (fun H : Matrix ι ι ℂ => H.det) hB
    rw [hDet, star_eq_conjTranspose, Matrix.det_mul, Matrix.det_conjTranspose] at h
    simpa [Complex.star_def, Complex.mul_re, Complex.normSq_apply] using (congrArg Complex.re h).symm
  have hUnit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr <| isUnit_iff_ne_zero.mpr fun hz => by
    simp [hz] at hBDet
  let b := (EuclideanSpace.basisFun ι ℂ).toBasis
  obtain ⟨u, hu⟩ := hUnit.map (Matrix.toLinAlgEquiv b).toMonoidHom
  let A := LinearMap.GeneralLinearGroup.toLinearEquiv u
  have hA : A.toLinearMap = Matrix.toEuclideanLin B := by
    change (u : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) = _
    rw [hu, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rfl
  refine ⟨A, ?_, ?_⟩
  · rw [hA, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, hBDet]
  · intro x
    have hQuad : star x ⬝ᵥ (G *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
      rw [hB]
      simp_rw [← Matrix.mulVec_mulVec, dotProduct_mulVec _ _ (B *ᵥ x), star_eq_conjTranspose,
        vecMul_conjTranspose, star_star]
    change ‖A.toLinearMap (toLp 2 x)‖ ^ (2 : ℕ) = _
    rw [hA, Matrix.toEuclideanLin_apply_piLp_toLp, norm_sq_eq_re_inner (𝕜 := ℂ),
      PiLp.inner_apply, hQuad]
    simp only [dotProduct, Pi.star_apply, RCLike.inner_apply', Complex.star_def, RCLike.re_eq_complex_re]

/-- A determinant-one positive definite Hermitian form over the ring of integers
of an imaginary quadratic field of planar covolume at most one has a unit vector
in complex ranks one through three. -/
theorem quadraticHermitianIntegerUnitVector (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (hTwo : finrank ℚ K = 2) (w : {v : InfinitePlace K // IsComplex v})
    (hPlane : ZLattice.covolume (complexPlaceIntegerLattice K w) volume ≤ 1)
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 3) (H : Matrix (Fin r) (Fin r) (𝓞 K))
    (hPos : ((complexPlaceIntegerHom K w).mapMatrix H).PosDef) (hDet : H.det = 1) :
    ∃ x : Fin r → 𝓞 K, x ≠ 0 ∧ ((star (complexPlaceIntegerHom K w ∘ x)) ⬝ᵥ
      ((complexPlaceIntegerHom K w).mapMatrix H *ᵥ (complexPlaceIntegerHom K w ∘ x))).re = 1 := by
  have hOne : nrComplexPlaces K = 1 := by
    have h := IsTotallyComplex.finrank (K := K)
    omega
  let ρ := complexPlaceIntegerHom K w
  let G := ρ.mapMatrix H
  have hGDet : G.det = 1 := by
    change (ρ.mapMatrix H).det = 1
    rw [← RingHom.map_det, hDet, map_one]
  obtain ⟨A, hADet, hNorm⟩ := complexHermitianDetOneNormModel G hPos hGDet
  have hCoordinates (x : Fin r → 𝓞 K) :
      complexIntegerCoordinates K (Fin r) w x = toLp 2 (ρ ∘ x) := rfl
  have hIntegral (x : Fin r → 𝓞 K) :
      ∃ n : ℕ, ‖A (complexIntegerCoordinates K (Fin r) w x)‖ ^ (2 : ℕ) = n := by
    rw [hCoordinates, hNorm]
    exact quadraticIntegralHermitianNorm K hTwo w H hPos x
  obtain ⟨x, hx, hLength⟩ :=
    complexIntegerPowerUnitVector K hOne w r hr hr' A hADet.le hPlane hIntegral
  rw [hCoordinates, hNorm] at hLength
  exact ⟨x, hx, hLength⟩

#print axioms complexHermitianDetOneNormModel
#print axioms quadraticHermitianIntegerUnitVector

end

end K124
