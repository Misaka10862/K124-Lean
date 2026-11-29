import GaussianStrictProbe
import GaussianClassicalTraceExclusion
import Mathlib.NumberTheory.Padics.Complex

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
  UpperTheory.V.Z.J UpperTheory.V.SmallClassNumbers

def gaussianShift62 : ℤ := 3 ^ 248 + 2 * 3 ^ 122 + 1

/-- The spectral comparison for an admissible Gaussian trace supplies a
classical Hecke eigenvector or an eigenvector of the unitary matrix pencil. -/
inductive GaussianSpectralTrace {n : ℕ} (F : Type*) [Field F]
    (E B : Matrix (Fin n) (Fin n) ℤ) (t : F) : Prop
  | typeIIFour (a : F) (v : GaussianC4HeckeCertificate.I → F) (hv : v ≠ 0)
      (he : (GaussianC4HeckeCertificate.heckeMatrix.map fun z => (z : F)).mulVec v = a • v)
      (ht : t = 1 + (a ^ 2 - 2 * (-1 : F) * (3 : F) ^ 124) / (3 : F) ^ 124)
  | typeIIEight (a : F) (v : GaussianC8HeckeCertificate.I → F) (hv : v ≠ 0)
      (he : (GaussianC8HeckeCertificate.heckeMatrix.map fun z => (z : F)).mulVec v = a • v)
      (ht : t = 1 + (a ^ 2 - 2 * (1 : F) * (3 : F) ^ 124) / (3 : F) ^ 124)
  | adjoint (a : F) (v : GaussianJplusHeckeCertificate.I → F) (hv : v ≠ 0)
      (he : (GaussianJplusHeckeCertificate.heckeMatrix.map fun z => (z : F)).mulVec v = a • v)
      (ht : t = (a ^ 2 / ((-1 : F) * (3 : F) ^ 62) - 2) ^ 2 - 1)
  | unitary (z a : F) (v : Fin n → F) (hv : v ≠ 0)
      (he : (B.map fun k => (k : F)).mulVec v =
        ((3 : F) ^ 122 * a) • (E.map fun k => (k : F)).mulVec v)
      (ha : a = (3 : F) ^ 2 * (z + z⁻¹) + (3 - 1))
      (ht : t = z + 1 + z⁻¹)

private theorem padicAlgClIntNorm {ℓ : ℕ} [Fact ℓ.Prime] (z : ℤ) :
    ‖(z : PadicAlgCl ℓ)‖ = ‖(z : ℚ_[ℓ])‖ := by
  simpa only [map_intCast] using PadicAlgCl.norm_extends ℓ (z : ℚ_[ℓ])

/-- The four classical certificates and the unitary pencil determinant
rule out every small trace having the stated spectral comparison. -/
theorem gaussianTraceNormLowerBoundOfSpectralComparison {n ℓ : ℕ} [Fact ℓ.Prime]
    (hH : ℓ ∣ candidate) (E B : Matrix (Fin n) (Fin n) ℤ)
    (hdet : ¬ (ℓ : ℤ) ∣ (gaussianShift62 • E - B).det) (t : PadicAlgCl ℓ)
    (h : GaussianSpectralTrace (PadicAlgCl ℓ) E B t) :
    1 ≤ ‖t - (1 + (3 : PadicAlgCl ℓ) ^ 124 + ((3 : PadicAlgCl ℓ) ^ 124)⁻¹)‖ := by
  let F := PadicAlgCl ℓ
  rcases h with ⟨a, v, hv, he, rfl⟩ | ⟨a, v, hv, he, rfl⟩ |
    ⟨a, v, hv, he, rfl⟩ | ⟨z, a, v, hv, he, ha, rfl⟩
  · exact gaussianTypeIIFourTraceLowerBound padicAlgClIntNorm hH a v hv he
  · exact gaussianTypeIIEightTraceLowerBound padicAlgClIntNorm hH a v hv he
  · have hp : ((3 : F) ^ 62) ^ 2 = (3 : F) ^ 124 := by rw [← pow_mul]
    have hi : (((3 : F) ^ 62)⁻¹) ^ 2 = ((3 : F) ^ 124)⁻¹ := by rw [inv_pow, hp]
    rw [show (1 + (3 : F) ^ 124 + ((3 : F) ^ 124)⁻¹) =
      1 + ((3 : F) ^ 62) ^ 2 + (((3 : F) ^ 62)⁻¹) ^ 2 by rw [hp, hi]]
    exact gaussianAdjointTraceLowerBound padicAlgClIntNorm hH a v hv he
  · by_contra hlarge
    have hq : (3 : F) ≠ 0 := by norm_num
    have hNormThree : ‖(3 : F)‖ ≤ 1 := by
      simpa only [Int.cast_ofNat] using
        (padicAlgClIntNorm (ℓ := ℓ) 3).trans_le (Padic.norm_int_le_one 3)
    have hqn : ‖(3 : F) ^ 124‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hNormThree
    have hsmall := unitaryShiftSmall62 (3 : F) z a hq hqn ha (lt_of_not_ge hlarge)
    have hshift : (gaussianShift62 : F) = (3 : F) ^ 248 + (3 - 1) * (3 : F) ^ 122 + 1 := by
      let f := Int.castRingHom F
      change f ((3 : ℤ) ^ 248 + 2 * 3 ^ 122 + 1) = _
      have hf3 : f (3 : ℤ) = (3 : F) := by simp [f]
      have hf2 : f (2 : ℤ) = (2 : F) := by simp [f]
      have htwo : (3 : F) - 1 = 2 := by norm_num
      rw [map_add, map_add, map_mul, map_pow, map_pow, map_one, hf2, hf3, htwo]
    have hsmall' : ‖(gaussianShift62 : F) - (3 : F) ^ 122 * a‖ < 1 := by
      rw [norm_sub_rev, hshift]
      exact hsmall
    let cast := Int.castRingHom F
    have hMap : (gaussianShift62 • E - B).map cast =
        (gaussianShift62 : F) • E.map cast - B.map cast := by
      ext i j
      change cast (gaussianShift62 * E i j - B i j) =
        (gaussianShift62 : F) * cast (E i j) - cast (B i j)
      rw [map_sub, map_mul]
      rfl
    have he' : ((gaussianShift62 • E - B).map fun k => (k : F)).mulVec v =
        ((gaussianShift62 : F) - (3 : F) ^ 122 * a) •
          (E.map fun k => (k : F)).mulVec v := by
      change ((gaussianShift62 • E - B).map cast).mulVec v = _
      rw [hMap, Matrix.sub_mulVec, Matrix.smul_mulVec]
      change (gaussianShift62 : F) • (E.map fun k => (k : F)).mulVec v -
        (B.map fun k => (k : F)).mulVec v = _
      rw [he, sub_smul]
    have hbound := determinantNormLeGeneralizedEigenvalueNorm
      (fun k => (padicAlgClIntNorm (ℓ := ℓ) k).trans_le (Padic.norm_int_le_one k))
      (gaussianShift62 • E - B) E _ v hv he'
    have hnorm := hbound.trans_lt hsmall'
    rw [padicAlgClIntNorm] at hnorm
    exact hdet (Padic.norm_intCast_lt_one_iff.mp hnorm)

/-- When the pointwise estimate and the actual Gaussian spectral comparison
are available, the certified matrix tests give strict Selmer vanishing. -/
theorem gaussianStrictSelmerVanishingOfSpectralComparison
    (pointwise : OneCharU_s)
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ n : ℕ} [Fact ℓ.Prime] (hlarge : 2 ^ 31 < ℓ) (hH : ℓ ∣ candidate)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ)
    (w : HeightOneSpectrum (𝓞 GaussianField))
    [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
    (A : ValuationSubring Ω) (σ : G GaussianField Ω)
    (hl : (ℓ : 𝓞 GaussianField) ∉ w.asIdeal) (hA : IsPlaceOver A w)
    (hσ : IsFrob A (normV w) σ)
    (E B : Matrix (Fin n) (Fin n) ℤ)
    (hdet : ¬ (ℓ : ℤ) ∣ (gaussianShift62 • E - B).det)
    (coverage : ∀ ρ : G GaussianField Ω →* GL (Fin 3) (Qbar ℓ),
      Adm3U_s ι 62 2 ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι 62 8 ρ →
      GaussianSpectralTrace (PadicAlgCl ℓ) E B (ρ σ).val.trace) :
    Vanish Ω ℓ c 62 := by
  by_contra hn
  obtain ⟨ρ, hAdm, hSmall⟩ := gaussianStrictProbe62 pointwise Ω hlarge c hc ι w A σ
    hl hA hσ hn
  exact (not_lt_of_ge (gaussianTraceNormLowerBoundOfSpectralComparison hH E B hdet _
    (coverage ρ hAdm))) hSmall

#print axioms gaussianTraceNormLowerBoundOfSpectralComparison
#print axioms gaussianStrictSelmerVanishingOfSpectralComparison

end K124
