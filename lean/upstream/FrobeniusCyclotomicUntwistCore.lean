import RankTwoScaledRoots
import Development.AutomorphicArithmetic.AutomorphicVarieties.BuildingsResidueChars.LevelTwistCyclotomicPow

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V.Af Polynomial

/-- Removing a cyclotomic twist from a rank-two Frobenius comparison uses arithmetic
Frobenius for the cyclotomic value and geometric Frobenius for the polynomial. -/
theorem frobEigOfNegativeCyclotomicTwist
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) (e : ℕ)
    (W : G K Ω →* GL (Fin 2) (Qbar ℓ))
    (w : HeightOneSpectrum (𝓞 K)) (hl : (ℓ : 𝓞 K) ∉ w.asIdeal)
    (B : Multiset ℂ)
    (htw : FrobEig ι (tw W (cycBar K Ω ℓ ^ (-(e : ℤ)))) w
      (B.map fun b => (normV w : ℂ) ^ e * b)) :
    FrobEig ι W w B := by
  intro A hA
  obtain ⟨hu, hf⟩ := htw A hA
  refine ⟨?_, ?_⟩
  · intro s hs
    have hcyc : cycBar K Ω ℓ s = 1 := by
      simp only [cycBar, MonoidHom.comp_apply,
        GlobalTheory.WeilDeligne.cycZ_of_mem_Ine hA hl hs, map_one]
    apply Units.ext
    have h := congrArg Units.val (hu s hs)
    rw [tw_val] at h
    simpa [MonoidHom.zpow_apply, hcyc] using h
  · intro σ hσ
    have hqNat : normV w ≠ 0 := by
      have hN : Ideal.absNorm w.asIdeal = normV w := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
        rfl
      rw [← hN]
      intro hz
      exact w.ne_bot (Ideal.absNorm_eq_zero_iff.mp hz)
    have hc : ((normV w : ℂ) ^ e) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hqNat)
    have hcyc : ((cycBar K Ω ℓ σ : (Qbar ℓ)ˣ) : Qbar ℓ) = (normV w : Qbar ℓ) := by
      change algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
        (((ReciprocityTheory.Gal.cycZ K Ω ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ]) = _
      rw [ReciprocityTheory.Gal.cycZ_of_isFrob hl hA hσ]
      simp
    have ht : (cycBar K Ω ℓ ^ (-(e : ℤ))) σ⁻¹ =
        (cycBar K Ω ℓ σ) ^ e := by
      rw [MonoidHom.zpow_apply, map_inv, zpow_neg, inv_zpow, inv_inv, zpow_natCast]
    have hm : (tw W (cycBar K Ω ℓ ^ (-(e : ℤ))) σ⁻¹).val.map ι.toRingHom =
        ((normV w : ℂ) ^ e) • (W σ⁻¹).val.map ι.toRingHom := by
      rw [tw_val, ht, Units.val_pow_eq_pow_val, hcyc]
      ext i j
      simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
    have h := hf σ hσ
    rw [← Matrix.charpoly_map, hm, Multiset.map_map] at h
    rw [← Matrix.charpoly_map]
    exact charpolyFinTwoOfScaledRoots _ hc _ B h

#print axioms frobEigOfNegativeCyclotomicTwist

end K124
