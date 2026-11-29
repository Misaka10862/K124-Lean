import NewformActualFrobenius
import RankTwoHeckePolynomial

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V.Af Polynomial

/-- At a good rational prime the geometric Frobenius of the untwisted
representation supplies exactly the normalized Hecke trace and determinant.
Unramifiedness is part of the same local comparison. -/
theorem newformHeckeAtProbeTrace
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) {e : ℕ} (he : 1 ≤ e)
    (f : Newform (2 * e + 1)) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    (hCont : Continuous W) (hSS : IsSSRep W)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(e : ℤ)))))
    (v : HeightOneSpectrum (𝓞 ℚ)) (hGood : ¬ normV v ∣ f.M)
    (hAway : (ℓ : 𝓞 ℚ) ∉ v.asIdeal) (hNorm : normV v ≠ 0)
    (A : ValuationSubring Ω) (hA : IsPlaceOver A v)
    (τ : G ℚ Ω) (hτ : IsFrob A (normV v) τ) :
    (∀ s ∈ Ine (F := ℚ) A, W s = 1) ∧
    (normV v : Qbar ℓ) ^ e * (W τ⁻¹).val.trace = ι.symm (f.a (normV v)) ∧
    (W τ⁻¹).val.det = ι.symm (f.χ (normV v : ZMod f.M)) := by
  obtain ⟨B, hB, hPoly⟩ := newformFrobeniusAtGoodPlace ι e he f W hCont hSS hDet hAtt
    v hGood hAway
  obtain ⟨hUnram, hGeometric⟩ := hB A hA
  have hFrob : ((W τ⁻¹).val.map ι.toRingHom).charpoly =
      (B.map fun b => X - C b).prod := by
    rw [Matrix.charpoly_map]
    exact hGeometric τ hτ
  have hExponent : 2 * e + 1 - 1 = 2 * e := by omega
  have hScale : (normV v : ℂ) ^ (2 * e + 1 - 1) = ((normV v : ℂ) ^ e) ^ 2 := by
    rw [hExponent, mul_comm (2 : ℕ) e, pow_mul]
  rw [Newform.heckePoly, hScale] at hPoly
  have hx : (normV v : ℂ) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hNorm)
  have hData := normalizedRankTwoHeckeData ((W τ⁻¹).val.map ι.toRingHom) B
    ((normV v : ℂ) ^ e) (f.a (normV v)) (f.χ (normV v : ZMod f.M)) hx hFrob hPoly
  refine ⟨hUnram, ?_, ?_⟩
  · apply ι.injective
    change ι.toRingHom ((normV v : Qbar ℓ) ^ e * (W τ⁻¹).val.trace) =
      ι (ι.symm (f.a (normV v)))
    rw [ι.apply_symm_apply, map_mul, map_pow, map_natCast, AddMonoidHom.map_trace]
    exact hData.1
  · apply ι.injective
    change ι.toRingHom ((W τ⁻¹).val.det) = ι (ι.symm (f.χ (normV v : ZMod f.M)))
    rw [ι.apply_symm_apply, RingHom.map_det]
    exact hData.2

#print axioms newformHeckeAtProbeTrace

end K124
