import RationalUnitaryBasisOfIntegralGram
import Mathlib.RingTheory.DedekindDomain.AdicValuation

namespace K124

open NumberField InfinitePlace IsDedekindDomain Module Matrix MeasureTheory
open scoped Classical

noncomputable section

/-- Entrywise integrality at all finite places and unit determinant at all
finite places give an actual matrix with unit determinant over the integer ring. -/
theorem integralMatrixOfValuations (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι K)
    (hEntries : ∀ (v : HeightOneSpectrum (𝓞 K)) i j, v.valuation K (G i j) ≤ 1)
    (hNonzero : G.det ≠ 0) (hDet : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K G.det = 1) :
    ∃ P : Matrix ι ι (𝓞 K), (algebraMap (𝓞 K) K).mapMatrix P = G ∧ IsUnit P.det := by
  let ρ := algebraMap (𝓞 K) K
  have hEntry (i j : ι) : ∃ a : 𝓞 K, ρ a = G i j :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (G i j) (fun v => hEntries v i j)
  choose a ha using hEntry
  let P := Matrix.of a
  have hMap : ρ.mapMatrix P = G := by
    apply Matrix.ext
    exact ha
  have hMapDet : ρ P.det = G.det := by rw [RingHom.map_det, hMap]
  have hInv : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K G.det⁻¹ ≤ 1 := by
    intro v
    rw [map_inv₀, hDet v, inv_one]
  obtain ⟨u, hu⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K G.det⁻¹ hInv
  have hProduct : P.det * u = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    change ρ (P.det * u) = ρ 1
    rw [map_mul, hMapDet, hu, map_one, mul_inv_cancel₀ hNonzero]
  exact ⟨P, hMap, ⟨⟨P.det, u, hProduct, (mul_comm _ _).trans hProduct⟩, rfl⟩⟩

/-- A rational basis whose Gram matrix is integral and unimodular at every
finite place can be made unitary by an invertible integral coordinate change. -/
theorem rationalUnitaryBasisOfGramValuations (K : Type*) [Field K] [NumberField K] [IsCMField K]
    [IsPrincipalIdealRing (𝓞 K)] (hTwo : finrank ℚ K = 2)
    (w : {v : InfinitePlace K // IsComplex v})
    (hPlane : ZLattice.covolume (complexPlaceIntegerLattice K w) volume ≤ 1)
    (r : ℕ) (hr : r ≤ 3) (B : Matrix (Fin r) (Fin r) K) (hB : IsUnit B)
    (hEntries : ∀ (v : HeightOneSpectrum (𝓞 K)) i j,
      v.valuation K ((((IsCMField.complexConj K).toRingHom.mapMatrix B)ᵀ * B) i j) ≤ 1)
    (hDet : ∀ v : HeightOneSpectrum (𝓞 K),
      v.valuation K (((IsCMField.complexConj K).toRingHom.mapMatrix B)ᵀ * B).det = 1) :
    ∃ U : Matrix (Fin r) (Fin r) (𝓞 K), IsUnit U ∧
      IsUnit (B * (algebraMap (𝓞 K) K).mapMatrix U) ∧
      ((IsCMField.complexConj K).toRingHom.mapMatrix (B * (algebraMap (𝓞 K) K).mapMatrix U))ᵀ *
        (B * (algebraMap (𝓞 K) K).mapMatrix U) = 1 := by
  let C := (IsCMField.complexConj K).toRingHom.mapMatrix B
  have hC : IsUnit C := hB.map (IsCMField.complexConj K).toRingHom.mapMatrix
  have hT : IsUnit Cᵀ := (Matrix.isUnit_iff_isUnit_det Cᵀ).mpr (by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det C).mp hC)
  have hNonzero : (Cᵀ * B).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (Cᵀ * B)).mp (hT.mul hB))
  obtain ⟨P, hP, hUnit⟩ := integralMatrixOfValuations K (Cᵀ * B) hEntries hNonzero hDet
  exact rationalUnitaryBasisOfIntegralGram K hTwo w hPlane r hr B hB P hUnit hP

#print axioms integralMatrixOfValuations
#print axioms rationalUnitaryBasisOfGramValuations

end

end K124
