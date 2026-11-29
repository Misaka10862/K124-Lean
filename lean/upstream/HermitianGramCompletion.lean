import HermitianGramValuations
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

namespace K124

open NumberField InfinitePlace IsDedekindDomain HeightOneSpectrum Module Matrix MeasureTheory
open scoped Classical

noncomputable section

/-- A Gram matrix that agrees with an invertible integral matrix in the
actual local completion is integral with unit determinant at that finite place. -/
theorem gramValuationsOfCompletedIntegralMatrix (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι K)
    (v : HeightOneSpectrum (𝓞 K)) (P : Matrix ι ι (v.adicCompletionIntegers K)) (hP : IsUnit P)
    (hMap : (v.adicCompletionIntegers K).subtype.mapMatrix P =
      (algebraMap K (v.adicCompletion K)).mapMatrix G) :
    (∀ i j, v.valuation K (G i j) ≤ 1) ∧ v.valuation K G.det = 1 := by
  let e := algebraMap K (v.adicCompletion K)
  let ρ := (v.adicCompletionIntegers K).subtype
  have hVal (a : K) : Valued.v (e a) = v.valuation K a := valuedAdicCompletion_eq_valuation' v a
  have hEq : ρ.mapMatrix P = e.mapMatrix G := hMap
  constructor
  · intro i j
    have hp : ρ (P i j) = e (G i j) := congrFun (congrFun hEq i) j
    rw [← hVal, ← hp]
    exact (P i j).property
  · have hD : ρ P.det = e G.det := by
      rw [RingHom.map_det, RingHom.map_det, hEq]
    rw [← hVal, ← hD]
    exact adicCompletionIntegers.isUnit_iff_valued_eq_one.mp ((Matrix.isUnit_iff_isUnit_det P).mp hP)

/-- A rational basis with locally invertible integral Gram matrices in all
finite completions admits an integral change of coordinates to a unitary basis. -/
theorem rationalUnitaryBasisOfCompletedGram (K : Type*) [Field K] [NumberField K] [IsCMField K]
    [IsPrincipalIdealRing (𝓞 K)] (hTwo : finrank ℚ K = 2)
    (w : {v : InfinitePlace K // IsComplex v})
    (hPlane : ZLattice.covolume (complexPlaceIntegerLattice K w) volume ≤ 1)
    (r : ℕ) (hr : r ≤ 3) (B : Matrix (Fin r) (Fin r) K) (hB : IsUnit B)
    (hLocal : ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ P : Matrix (Fin r) (Fin r) (v.adicCompletionIntegers K), IsUnit P ∧
        (v.adicCompletionIntegers K).subtype.mapMatrix P = (algebraMap K (v.adicCompletion K)).mapMatrix
          (((IsCMField.complexConj K).toRingHom.mapMatrix B)ᵀ * B)) :
    ∃ U : Matrix (Fin r) (Fin r) (𝓞 K), IsUnit U ∧
      IsUnit (B * (algebraMap (𝓞 K) K).mapMatrix U) ∧
      ((IsCMField.complexConj K).toRingHom.mapMatrix (B * (algebraMap (𝓞 K) K).mapMatrix U))ᵀ *
        (B * (algebraMap (𝓞 K) K).mapMatrix U) = 1 := by
  let G := ((IsCMField.complexConj K).toRingHom.mapMatrix B)ᵀ * B
  have hVal (v : HeightOneSpectrum (𝓞 K)) :
      (∀ i j, v.valuation K (G i j) ≤ 1) ∧ v.valuation K G.det = 1 := by
    obtain ⟨P, hP, hMap⟩ := hLocal v
    exact gramValuationsOfCompletedIntegralMatrix K G v P hP hMap
  exact rationalUnitaryBasisOfGramValuations K hTwo w hPlane r hr B hB
    (fun v => (hVal v).1) (fun v => (hVal v).2)

#print axioms gramValuationsOfCompletedIntegralMatrix
#print axioms rationalUnitaryBasisOfCompletedGram

end

end K124
