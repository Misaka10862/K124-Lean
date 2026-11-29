import LowRankUnimodularHermitian

namespace K124

open NumberField InfinitePlace Module Matrix MeasureTheory
open scoped Classical ComplexOrder

noncomputable section

/-- A rational basis with unimodular integral Gram matrix can be changed
by a unimodular integral coordinate matrix into a unitary basis. -/
theorem rationalUnitaryBasisOfIntegralGram (K : Type*) [Field K] [NumberField K] [IsCMField K]
    [IsPrincipalIdealRing (𝓞 K)] (hTwo : finrank ℚ K = 2)
    (w : {v : InfinitePlace K // IsComplex v})
    (hPlane : ZLattice.covolume (complexPlaceIntegerLattice K w) volume ≤ 1)
    (r : ℕ) (hr : r ≤ 3) (B : Matrix (Fin r) (Fin r) K) (hB : IsUnit B)
    (G : Matrix (Fin r) (Fin r) (𝓞 K)) (hDet : IsUnit G.det)
    (hGram : (algebraMap (𝓞 K) K).mapMatrix G =
      (((IsCMField.complexConj K).toRingHom.mapMatrix B)ᵀ * B)) :
    ∃ U : Matrix (Fin r) (Fin r) (𝓞 K), IsUnit U ∧
      IsUnit (B * (algebraMap (𝓞 K) K).mapMatrix U) ∧
      ((IsCMField.complexConj K).toRingHom.mapMatrix (B * (algebraMap (𝓞 K) K).mapMatrix U))ᵀ *
        (B * (algebraMap (𝓞 K) K).mapMatrix U) = 1 := by
  let η := algebraMap (𝓞 K) K
  let ρ := w.val.embedding
  let j := complexPlaceIntegerHom K w
  let ci := (IsCMField.ringOfIntegersComplexConj K).toRingHom
  let ck := (IsCMField.complexConj K).toRingHom
  have hGram' : η.mapMatrix G = (ck.mapMatrix B)ᵀ * B := hGram
  have hConj : ρ.mapMatrix ((ck.mapMatrix B)ᵀ) = (ρ.mapMatrix B)ᴴ := by
    apply Matrix.ext
    intro i k
    change ρ (ck (B k i)) = star (ρ (B k i))
    simp [ρ, ck]
  have hComplex : j.mapMatrix G = (ρ.mapMatrix B)ᴴ * (ρ.mapMatrix B) := by
    have hm : ρ.mapMatrix (η.mapMatrix G) = ρ.mapMatrix ((ck.mapMatrix B)ᵀ * B) :=
      congrArg (fun A : Matrix (Fin r) (Fin r) K => ρ.mapMatrix A) hGram'
    change j.mapMatrix G = _ at hm
    rw [map_mul, hConj] at hm
    exact hm
  have hPos : (j.mapMatrix G).PosDef := by
    rw [hComplex]
    have hInjective : Function.Injective (ρ.mapMatrix B).mulVec :=
      Matrix.mulVec_injective_of_isUnit (hB.map ρ.mapMatrix)
    exact Matrix.PosDef.conjTranspose_mul_self _ hInjective
  obtain ⟨U, hU, hCongr⟩ := quadraticLowRankUnimodularHermitianStandard K hTwo w hPlane r hr G hPos hDet
  have hAdj : (ck.mapMatrix (η.mapMatrix U))ᵀ = η.mapMatrix ((ci.mapMatrix U)ᵀ) := rfl
  have hCongr' : ((ci.mapMatrix U)ᵀ * G) * U = 1 := hCongr
  refine ⟨U, hU, hB.mul (hU.map η.mapMatrix), ?_⟩
  change (ck.mapMatrix (B * η.mapMatrix U))ᵀ * (B * η.mapMatrix U) = 1
  calc
    _ = (η.mapMatrix ((ci.mapMatrix U)ᵀ) * ((ck.mapMatrix B)ᵀ * B)) * η.mapMatrix U := by
      rw [map_mul, Matrix.transpose_mul, hAdj]
      simp only [mul_assoc]
    _ = η.mapMatrix (((ci.mapMatrix U)ᵀ * G) * U) := by
      rw [← hGram', map_mul, map_mul]
    _ = 1 := by rw [hCongr', map_one]

#print axioms rationalUnitaryBasisOfIntegralGram

end

end K124
