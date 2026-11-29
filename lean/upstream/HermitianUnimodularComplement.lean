import QuadraticIntegralHermitianNorm

namespace K124

open NumberField InfinitePlace Module Matrix
open scoped Classical ComplexOrder

noncomputable section

variable (K : Type*) [Field K] [NumberField K] [IsCMField K]

/-- A unit of an imaginary quadratic integer ring with positive real complex image is one. -/
theorem positiveEmbeddedIntegerUnitEqOne (hTwo : finrank ℚ K = 2)
    (w : {v : InfinitePlace K // IsComplex v}) (a : 𝓞 K) (ha : IsUnit a)
    (hPos : 0 < complexPlaceIntegerHom K w a) : a = 1 := by
  obtain ⟨u, rfl⟩ := ha
  let ρ := complexPlaceIntegerHom K w
  have hPosParts := RCLike.pos_iff.mp hPos
  obtain ⟨n, hn⟩ := complexPlaceIntegerOfReal K hTwo w ↑u hPosParts.2
  have hProd : ρ (u : 𝓞 K) * ρ (↑u⁻¹ : 𝓞 K) = 1 := by
    rw [← map_mul]
    simp
  have hnPos : 0 < (n : ℝ) := by simpa [hn] using hPosParts.1
  have hIm : (n : ℝ) * (ρ (↑u⁻¹ : 𝓞 K)).im = 0 := by
    change complexPlaceIntegerHom K w ↑u * ρ (↑u⁻¹ : 𝓞 K) = 1 at hProd
    rw [hn] at hProd
    simpa [Complex.mul_im] using congrArg Complex.im hProd
  have hInvIm : (ρ (↑u⁻¹ : 𝓞 K)).im = 0 := (mul_eq_zero.mp hIm).resolve_left hnPos.ne'
  obtain ⟨m, hm⟩ := complexPlaceIntegerOfReal K hTwo w (↑u⁻¹ : 𝓞 K) hInvIm
  have hInts : n * m = 1 := by
    change complexPlaceIntegerHom K w ↑u * complexPlaceIntegerHom K w (↑u⁻¹ : 𝓞 K) = 1 at hProd
    rw [hn, hm] at hProd
    exact_mod_cast hProd
  have hnUnit : IsUnit n := isUnit_iff_dvd_one.mpr ⟨m, hInts.symm⟩
  have hnPosInt : 0 < n := by exact_mod_cast hnPos
  have hnOne : n = 1 := (Int.isUnit_iff.mp hnUnit).resolve_right (by omega)
  have hInj : Function.Injective ρ := w.val.embedding.injective.comp
    (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  apply hInj
  change complexPlaceIntegerHom K w ↑u = ρ 1
  rw [hn, hnOne, map_one, Int.cast_one]

/-- Positive definiteness and a unit determinant over the integer ring force determinant one. -/
theorem positiveIntegralHermitianUnitDetOne (hTwo : finrank ℚ K = 2)
    (w : {v : InfinitePlace K // IsComplex v}) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι (𝓞 K)) (hPos : ((complexPlaceIntegerHom K w).mapMatrix H).PosDef)
    (hUnit : IsUnit H.det) : H.det = 1 := by
  apply positiveEmbeddedIntegerUnitEqOne K hTwo w H.det hUnit
  rw [RingHom.map_det]
  exact hPos.det_pos

/-- A unimodular integral congruence that splits off a unit line leaves a
positive definite Gram block of determinant one on the complement. -/
theorem positiveIntegralHermitianComplement (hTwo : finrank ℚ K = 2)
    (w : {v : InfinitePlace K // IsComplex v}) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (𝓞 K)) (D : Matrix ι ι (𝓞 K))
    (hPos : ((complexPlaceIntegerHom K w).mapMatrix H).PosDef)
    (hH : IsUnit H.det) (hU : IsUnit U)
    (hBlock : (((IsCMField.ringOfIntegersComplexConj K).toRingHom.mapMatrix U)ᵀ * H) * U =
      Matrix.fromBlocks (1 : Matrix Unit Unit (𝓞 K)) 0 0 D) :
    ((complexPlaceIntegerHom K w).mapMatrix D).PosDef ∧ D.det = 1 := by
  let ρ := complexPlaceIntegerHom K w
  let c := (IsCMField.ringOfIntegersComplexConj K).toRingHom
  have hStar : ρ.mapMatrix ((c.mapMatrix U)ᵀ) = (ρ.mapMatrix U)ᴴ := by
    apply Matrix.ext
    intro i j
    change ρ (c (U j i)) = star (ρ (U j i))
    simp [ρ, c, complexPlaceIntegerHom]
  have hBase : ρ.mapMatrix (Matrix.fromBlocks (1 : Matrix Unit Unit (𝓞 K)) 0 0 D) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (ρ.mapMatrix D) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks]
  have hBlock' : ((c.mapMatrix U)ᵀ * H) * U = Matrix.fromBlocks (1 : Matrix Unit Unit (𝓞 K)) 0 0 D :=
    hBlock
  have hMapped : (ρ.mapMatrix U)ᴴ * (ρ.mapMatrix H) * (ρ.mapMatrix U) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (ρ.mapMatrix D) := by
    calc
      _ = ρ.mapMatrix (((c.mapMatrix U)ᵀ * H) * U) := by rw [map_mul, map_mul, hStar]
      _ = _ := by rw [hBlock', hBase]
  have hI : Function.Injective (ρ.mapMatrix U).mulVec := Matrix.mulVec_injective_of_isUnit
    (hU.map ρ.mapMatrix)
  have hNew : ((ρ.mapMatrix U)ᴴ * (ρ.mapMatrix H) * (ρ.mapMatrix U)).PosDef :=
    hPos.conjTranspose_mul_mul_same hI
  rw [hMapped] at hNew
  have hDPos : (ρ.mapMatrix D).PosDef := hNew.submatrix Sum.inr_injective
  have hEq := congrArg Matrix.det hBlock'
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hEq
  have hUDet := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hDUnit : IsUnit D.det := by
    rw [← hEq]
    exact ((hUDet.map c).mul hH).mul hUDet
  exact ⟨hDPos, positiveIntegralHermitianUnitDetOne K hTwo w D hDPos hDUnit⟩

#print axioms positiveEmbeddedIntegerUnitEqOne
#print axioms positiveIntegralHermitianUnitDetOne
#print axioms positiveIntegralHermitianComplement

end

end K124
