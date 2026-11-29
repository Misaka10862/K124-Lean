import LowRankUnimodularHermitian
import EisensteinStrictProbe

namespace K124

open Module NumberField InfinitePlace Matrix MeasureTheory
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
open scoped Classical ComplexOrder

/-- Every positive unimodular Gaussian integral Hermitian Gram matrix of
rank at most three is congruent to the identity over the integer ring. -/
theorem gaussianLowRankUnimodularHermitianStandard
    (w : {v : InfinitePlace GaussianField // IsComplex v}) (r : ℕ) (hr : r ≤ 3)
    (H : Matrix (Fin r) (Fin r) (𝓞 GaussianField))
    (hPos : ((complexPlaceIntegerHom GaussianField w).mapMatrix H).PosDef) (hUnit : IsUnit H.det) :
    ∃ U : Matrix (Fin r) (Fin r) (𝓞 GaussianField), IsUnit U ∧
      (((IsCMField.ringOfIntegersComplexConj GaussianField).toRingHom.mapMatrix U)ᵀ * H) * U = 1 := by
  let _ : IsPrincipalIdealRing (𝓞 GaussianField) := classNumber_eq_one_iff.mp gaussianClassNumber
  exact quadraticLowRankUnimodularHermitianStandard GaussianField gaussianFinrank w
    (gaussianComplexIntegerLatticeCovolume w).le r hr H hPos hUnit

/-- Every positive unimodular Eisenstein integral Hermitian Gram matrix of
rank at most three is congruent to the identity over the integer ring. -/
theorem eisensteinLowRankUnimodularHermitianStandard
    (w : {v : InfinitePlace (Kstar 3) // IsComplex v}) (r : ℕ) (hr : r ≤ 3)
    (H : Matrix (Fin r) (Fin r) (𝓞 (Kstar 3)))
    (hPos : ((complexPlaceIntegerHom (Kstar 3) w).mapMatrix H).PosDef) (hUnit : IsUnit H.det) :
    ∃ U : Matrix (Fin r) (Fin r) (𝓞 (Kstar 3)), IsUnit U ∧
      (((IsCMField.ringOfIntegersComplexConj (Kstar 3)).toRingHom.mapMatrix U)ᵀ * H) * U = 1 := by
  obtain ⟨hDisc, _, hRank, _⟩ := kstar 3 Nat.prime_three (by norm_num)
  have hComplex : nrComplexPlaces (Kstar 3) = 1 := by
    have h := IsTotallyComplex.finrank (K := Kstar 3)
    omega
  let _ : IsPrincipalIdealRing (𝓞 (Kstar 3)) := by
    apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
    rw [hDisc, hRank, hComplex]
    have hπ := Real.pi_gt_three
    norm_num [Nat.factorial]
    nlinarith [sq_nonneg (Real.pi - 3)]
  have hPlane : ZLattice.covolume (complexPlaceIntegerLattice (Kstar 3) w) volume ≤ 1 := by
    rw [eisensteinComplexIntegerLatticeCovolume, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact quadraticLowRankUnimodularHermitianStandard (Kstar 3) hRank w hPlane r hr H hPos hUnit

#print axioms gaussianLowRankUnimodularHermitianStandard
#print axioms eisensteinLowRankUnimodularHermitianStandard

end K124
