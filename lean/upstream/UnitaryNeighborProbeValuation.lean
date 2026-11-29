import UnitaryConcreteNeighborCosets
import UnitaryInertProbeIdeals

/-! The checked primitive numerators have denominator exactly `q` at their
unique probe place. After multiplication by `q`, both unitary matrices are
integral there. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField IsDedekindDomain HeightOneSpectrum
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {b : ℤ} {K : Type} [Field K] [NumberField K] [IsCMField K]

omit [IsCMField K] in
private theorem completionValuationOfInteger (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K x)) = v.intValuation x := by
  exact (valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K x)).trans (valuation_of_algebraMap _ _)

omit [IsCMField K] in
theorem probePrime_valuation (q : ℕ) (hq : q ≠ 0)
    (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime) :
    let v := principalProbePlace K q hq hp
    Valued.v (q : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
  let v := principalProbePlace K q hq hp
  have hInt : v.intValuation (q : 𝓞 K) = WithZero.exp (-1 : ℤ) :=
    v.intValuation_singleton (Nat.cast_ne_zero.mpr hq) rfl
  simpa only [map_natCast] using (completionValuationOfInteger v (q : 𝓞 K)).trans hInt

omit [IsCMField K] in
private theorem probeFraction_mem_iff (q : ℕ) (hq : q ≠ 0)
    (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime) (x : 𝓞 K) :
    let v := principalProbePlace K q hq hp
    algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K x) / (q : v.adicCompletion K) ∈
      v.adicCompletionIntegers K ↔ (q : 𝓞 K) ∣ x := by
  let v := principalProbePlace K q hq hp
  have hVal : Valued.v (q : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := probePrime_valuation q hq hp
  have hPos : 0 < Valued.v (q : v.adicCompletion K) := by
    rw [hVal]
    exact WithZero.zero_lt_coe _
  have hv : v.asIdeal = Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K)) := rfl
  change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K x) /
    (q : v.adicCompletion K)) ≤ 1 ↔ (q : 𝓞 K) ∣ x
  rw [map_div₀, div_le_one₀ hPos, hVal, completionValuationOfInteger]
  simpa only [Nat.cast_one, pow_one, hv, Ideal.mem_span_singleton] using v.intValuation_le_pow_iff_mem x 1

theorem probeUnscale_integral_iff (e : Coeff b ≃+* 𝓞 K) (q : ℕ) (hq : q ≠ 0)
    (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime) (M : Numerator b) :
    let v := principalProbePlace K q hq hp
    (∀ i j, (algebraMap K (v.adicCompletion K)).mapMatrix
      (unscale (coefficientEmbedding e) q M) i j ∈ v.adicCompletionIntegers K) ↔ entriesDivisible q M := by
  let v := principalProbePlace K q hq hp
  let L := v.adicCompletion K
  let loc := algebraMap K L
  have hDvd (x : Coeff b) :
      (q : 𝓞 K) ∣ e x ↔ (q : ℤ) ∣ x.re ∧ (q : ℤ) ∣ x.im := by
    rw [← map_natCast e q, map_dvd_iff e]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y.re, by simp [QuadraticAlgebra.re_mul]⟩, ⟨y.im, by simp [QuadraticAlgebra.im_mul]⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨d, hd⟩⟩
      refine ⟨⟨a, d⟩, QuadraticAlgebra.ext ?_ ?_⟩
      · simpa [QuadraticAlgebra.re_mul] using ha
      · simpa [QuadraticAlgebra.im_mul] using hd
  suffices ∀ i j, loc.mapMatrix (unscale (coefficientEmbedding e) q M) i j ∈ v.adicCompletionIntegers K ↔
      (q : ℤ) ∣ (M i j).re ∧ (q : ℤ) ∣ (M i j).im from
    ⟨fun h i j => (this i j).1 (h i j), fun h i j => (this i j).2 (h i j)⟩
  intro i j
  have hEntry : loc.mapMatrix (unscale (coefficientEmbedding e) q M) i j =
      loc (algebraMap (𝓞 K) K (e (M i j))) / (q : L) := by
    change loc ((q : K)⁻¹ * algebraMap (𝓞 K) K (e (M i j))) = _
    rw [map_mul, map_inv₀, map_natCast, div_eq_mul_inv, mul_comm]
  rw [hEntry]
  have hFraction : loc (algebraMap (𝓞 K) K (e (M i j))) / (q : L) ∈ v.adicCompletionIntegers K ↔
      (q : 𝓞 K) ∣ e (M i j) := probeFraction_mem_iff q hq hp (e (M i j))
  exact hFraction.trans (hDvd _)

omit [IsCMField K] in
theorem timesProbe_unscale_integral (e : Coeff b ≃+* 𝓞 K) (q : ℕ) (hq : q ≠ 0)
    (M : Numerator b) (v : HeightOneSpectrum (𝓞 K)) (i j : Fin 3) :
    (q : v.adicCompletion K) * (algebraMap K (v.adicCompletion K)).mapMatrix
      (unscale (coefficientEmbedding e) q M) i j ∈ v.adicCompletionIntegers K := by
  let L := v.adicCompletion K
  let loc := algebraMap K L
  change (q : L) * loc ((q : K)⁻¹ * algebraMap (𝓞 K) K (e (M i j))) ∈ _
  rw [← map_natCast loc q, ← map_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq), one_mul]
  have hMap : loc (algebraMap (𝓞 K) K (e (M i j))) = algebraMap (𝓞 K) L (e (M i j)) := by
    exact (IsScalarTower.algebraMap_apply (𝓞 K) K L (e (M i j))).symm
  rw [hMap]
  exact coe_mem_adicCompletionIntegers v (e (M i j))

theorem inverseRepresentative_nonintegralAtProbe (e : Coeff b ≃+* 𝓞 K)
    (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
    (q : ℕ) (hq : q ≠ 0) (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime)
    (M : Numerator b) (hM : scaledUnitary q M) :
    let v := principalProbePlace K q hq hp
    ¬ ∀ i j, finiteAdeleMatrixAt K (Fin 3) v (finiteUnitaryMatrix K 3
      (adelicInverseRepresentative e he q hq M hM)).val i j ∈ v.adicCompletionIntegers K := by
  let v := principalProbePlace K q hq hp
  let g := rationalRepresentative (coefficientEmbedding e) he q hq M hM
  change ¬ ∀ i j, finiteAdeleMatrixAt K (Fin 3) v
    (finiteUnitaryMatrix K 3 (finPtHom g⁻¹)).val i j ∈ v.adicCompletionIntegers K
  intro h
  rw [finiteUnitaryMatrix_finPtHom K 3 g⁻¹] at h
  have hd := (probeUnscale_integral_iff e q hq hp (adjoint M)).1 h
  exact (scaledUnitary_conjugate hM).2.2 fun i j => hd j i

#print axioms probePrime_valuation
#print axioms probeUnscale_integral_iff
#print axioms timesProbe_unscale_integral
#print axioms inverseRepresentative_nonintegralAtProbe

end

end K124.UnitaryNeighbors
