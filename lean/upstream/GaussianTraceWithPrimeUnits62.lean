import GaussianProbePrimeUnits62
import GaussianSelmerComparison

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124

open private typeIITraceLowerBound normThreePowerLeOne adjointMatricesAgree from GaussianClassicalTraceExclusion
open private padicAlgClIntNorm from GaussianSelmerComparison

private theorem gaussianAdjointWithUnits {ℓ : ℕ} [Fact ℓ.Prime]
    (units : GaussianProbePrimeUnits62 ℓ) (a : PadicAlgCl ℓ)
    (v : GaussianJplusHeckeCertificate.I → PadicAlgCl ℓ) (hv : v ≠ 0)
    (he : (GaussianJplusHeckeCertificate.heckeMatrix.map fun z => (z : PadicAlgCl ℓ)).mulVec v = a • v) :
    1 ≤ ‖((a ^ 2 / ((-1 : PadicAlgCl ℓ) * (3 : PadicAlgCl ℓ) ^ 62) - 2) ^ 2 - 1) -
      (1 + ((3 : PadicAlgCl ℓ) ^ 62) ^ 2 + (((3 : PadicAlgCl ℓ) ^ 62)⁻¹) ^ 2)‖ := by
  let F := PadicAlgCl ℓ
  by_contra h
  have hx : (3 : F) ^ 62 ≠ 0 := pow_ne_zero 62 (by norm_num)
  have hn : ‖(-1 : F) * (3 : F) ^ 62‖ ≤ 1 := by
    simpa only [neg_one_mul, norm_neg] using normThreePowerLeOne (ℓ := ℓ) padicAlgClIntNorm 62
  rcases adjointShiftEitherSmall a (-1) ((3 : F) ^ 62) (by norm_num) hx hn
      (lt_of_not_ge h) with hp | hm
  · have hUnit := shiftedHeckeEigenvalueNormLowerBound padicAlgClIntNorm
      GaussianJplusHeckeCertificate.heckeMatrix GaussianJplusHeckeCertificate.shift a v hv he units.jplus
    have hs : (GaussianJplusHeckeCertificate.shift : F) = -(((3 : F) ^ 62 + 1) ^ 2) := by
      simp only [GaussianJplusHeckeCertificate.shift, Int.cast_neg, Int.cast_pow,
        Int.cast_add, Int.cast_ofNat, Int.cast_one]
    rw [hs] at hUnit
    exact (not_lt_of_ge hUnit) (by simpa only [neg_one_mul] using hp)
  · have he' : (GaussianJminusHeckeCertificate.heckeMatrix.map fun z => (z : F)).mulVec v =
        a • v := by rwa [adjointMatricesAgree]
    have hUnit := shiftedHeckeEigenvalueNormLowerBound padicAlgClIntNorm
      GaussianJminusHeckeCertificate.heckeMatrix GaussianJminusHeckeCertificate.shift a v hv he' units.jminus
    have hs : (GaussianJminusHeckeCertificate.shift : F) = ((3 : F) ^ 62 - 1) ^ 2 := by
      simp only [GaussianJminusHeckeCertificate.shift, Int.cast_pow, Int.cast_sub,
        Int.cast_ofNat, Int.cast_one]
    rw [hs] at hUnit
    exact (not_lt_of_ge hUnit) (by simpa only [neg_one_mul, sub_eq_add_neg] using hm)

/-- The actual Gaussian comparison excludes a small trace at any prime
for which the five shifted determinants have been verified to be units. -/
theorem gaussianTraceNormLowerBoundOfPrimeUnits62 {ℓ : ℕ} [Fact ℓ.Prime]
    (units : GaussianProbePrimeUnits62 ℓ) (t : PadicAlgCl ℓ)
    (h : GaussianSpectralTrace (PadicAlgCl ℓ) GaussianPair.evaluation GaussianPair.action t) :
    1 ≤ ‖t - (1 + (3 : PadicAlgCl ℓ) ^ 124 + ((3 : PadicAlgCl ℓ) ^ 124)⁻¹)‖ := by
  let F := PadicAlgCl ℓ
  rcases h with ⟨a, v, hv, he, rfl⟩ | ⟨a, v, hv, he, rfl⟩ |
    ⟨a, v, hv, he, rfl⟩ | ⟨z, a, v, hv, he, ha, rfl⟩
  · apply typeIITraceLowerBound padicAlgClIntNorm (-1) a (by norm_num)
      GaussianC4HeckeCertificate.heckeMatrix GaussianC4HeckeCertificate.shift _ v hv he units.c4
    let f := Int.castRingHom F
    change f (((3 : ℤ) ^ 124 - 1) ^ 2) = ((3 : F) ^ 124 + -1) ^ 2
    have hf : f (3 : ℤ) = (3 : F) := by simp [f]
    rw [map_pow, map_sub, map_pow, map_one, hf, sub_eq_add_neg]
  · apply typeIITraceLowerBound padicAlgClIntNorm 1 a (by norm_num)
      GaussianC8HeckeCertificate.heckeMatrix GaussianC8HeckeCertificate.shift _ v hv he units.c8
    simp only [GaussianC8HeckeCertificate.shift, Int.cast_pow, Int.cast_add,
      Int.cast_ofNat, Int.cast_one]
  · have hp : ((3 : F) ^ 62) ^ 2 = (3 : F) ^ 124 := by rw [← pow_mul]
    have hi : (((3 : F) ^ 62)⁻¹) ^ 2 = ((3 : F) ^ 124)⁻¹ := by rw [inv_pow, hp]
    rw [show (1 + (3 : F) ^ 124 + ((3 : F) ^ 124)⁻¹) =
      1 + ((3 : F) ^ 62) ^ 2 + (((3 : F) ^ 62)⁻¹) ^ 2 by rw [hp, hi]]
    exact gaussianAdjointWithUnits units a v hv he
  · by_contra hlarge
    have hq : (3 : F) ≠ 0 := by norm_num
    have hqn : ‖(3 : F) ^ 124‖ ≤ 1 := normThreePowerLeOne (ℓ := ℓ) padicAlgClIntNorm 124
    have hsmall := unitaryShiftSmall62 (3 : F) z a hq hqn ha (lt_of_not_ge hlarge)
    have hshift : (GaussianPair.shift : F) = (3 : F) ^ 248 + (3 - 1) * (3 : F) ^ 122 + 1 := by
      let f := Int.castRingHom F
      change f ((3 : ℤ) ^ 248 + 2 * 3 ^ 122 + 1) = _
      have hf3 : f (3 : ℤ) = (3 : F) := by simp [f]
      have hf2 : f (2 : ℤ) = (2 : F) := by simp [f]
      have htwo : (3 : F) - 1 = 2 := by norm_num
      rw [map_add, map_add, map_mul, map_pow, map_pow, map_one, hf2, hf3, htwo]
    have hsmall' : ‖(GaussianPair.shift : F) - (3 : F) ^ 122 * a‖ < 1 := by
      rw [norm_sub_rev, hshift]
      exact hsmall
    let cast := Int.castRingHom F
    let E := GaussianPair.evaluation
    let B := GaussianPair.action
    have hMap : (GaussianPair.shift • E - B).map cast = (GaussianPair.shift : F) • E.map cast - B.map cast := by
      ext i j
      change cast (GaussianPair.shift * E i j - B i j) =
        (GaussianPair.shift : F) * cast (E i j) - cast (B i j)
      rw [map_sub, map_mul]
      rfl
    have he' : (GaussianPair.original.map fun k => (k : F)).mulVec v =
        ((GaussianPair.shift : F) - (3 : F) ^ 122 * a) • (E.map fun k => (k : F)).mulVec v := by
      change ((GaussianPair.shift • E - B).map cast).mulVec v = _
      rw [hMap, Matrix.sub_mulVec, Matrix.smul_mulVec]
      change (GaussianPair.shift : F) • (E.map fun k => (k : F)).mulVec v -
        (B.map fun k => (k : F)).mulVec v = _
      rw [he, sub_smul]
    have hbound := determinantNormLeGeneralizedEigenvalueNorm
      (fun k => (padicAlgClIntNorm (ℓ := ℓ) k).trans_le (Padic.norm_int_le_one k))
      GaussianPair.original E _ v hv he'
    have hnorm := hbound.trans_lt hsmall'
    rw [padicAlgClIntNorm] at hnorm
    exact units.unitary (Padic.norm_intCast_lt_one_iff.mp hnorm)

#print axioms gaussianTraceNormLowerBoundOfPrimeUnits62

end K124
