import EisensteinStrictProbe
import GaussianStrictProbe
import SmallPrimeCover62

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.HV
  UpperTheory.V.Base UpperTheory.V.Z.J UpperTheory.V.SmallClassNumbers
open private valuation_not_lt_of_coprime characterModTwo from GaussianGD

private theorem gaussianGdAbove83
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Algebra GaussianField Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (h83 : 83 < ℓ) {O : Type} [CommRing O] :
    GD Ω GaussianField ℓ 62 (1 : DirichletCharacter O 2) := by
  refine ⟨by omega, by decide, by decide, ?_, characterModTwo _, ?_,
    gaussianFinrank, gaussianTotallyComplex, ?_, ?_, weightCondition62 Fact.out h83⟩
  · rw [orderOf_one, Nat.dvd_one]
    omega
  · show (1 : DirichletCharacter O 2) (-1) = (-1) ^ 62
    rw [(by decide : Even 62).neg_one_pow, MulChar.one_apply isUnit_one.neg]
  · rw [gaussianDiscriminant, gaussianClassNumber]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < ((-4 : ℤ).natAbs * 1)) hd
    norm_num at this
    omega
  · intro hle
    obtain ⟨A, hA⟩ := (UpperTheory.V.Chr.placesQ Ω).1 2 Nat.prime_two
    refine gaussian_inertia_not_fixed Ω A hA (le_trans (le_inf (fun g hg => ?_) fun g _ => ?_) hle)
    · have hcop := (Nat.coprime_primes Nat.prime_two (Fact.out : Nat.Prime ℓ)).2 (by omega)
      have h1 : cycZ ℚ Ω ℓ g = 1 := (places ℚ Ω ℓ A).2.2.2
        (valuation_not_lt_of_coprime A hcop hA) hg
      show cycMod ℚ Ω ℓ 1 g = 1
      simp [cycMod, h1]
    · show (chiP ℓ (1 : DirichletCharacter O 2)).toUnitHom (Chr.cls ℚ Ω 2 g) = 1
      rw [Subsingleton.elim (Chr.cls ℚ Ω 2 g) 1, map_one]

/-- The Eisenstein probes give actual near traces for coefficient primes above 83. -/
theorem eisensteinStrictProbeAbove83
    (pointwise : OneCharU_s)
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (h83 : 83 < ℓ)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ)
    (q : ℕ) (hq : q ∈ ({2, 5} : Set ℕ))
    (w : HeightOneSpectrum (𝓞 (Kstar 3))) [w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (A : ValuationSubring Ω) (σ : G (Kstar 3) Ω)
    (hl : (ℓ : 𝓞 (Kstar 3)) ∉ w.asIdeal) (hA : IsPlaceOver A w)
    (hσ : IsFrob A (normV w) σ) (hnonzero : ¬ Vanish Ω ℓ c 62) :
    ∃ ρ : G (Kstar 3) Ω →* GL (Fin 3) (Qbar ℓ),
      (Adm3U_s ι 62 2 ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι 62 6 ρ) ∧
      ‖(ρ σ).val.trace - (1 + (q : Qbar ℓ) ^ 124 + ((q : Qbar ℓ) ^ 124)⁻¹)‖ < 1 := by
  obtain ⟨ρ, hadm, ht⟩ := smallTraceWitnessOfStrictSelmerClass pointwise Ω (Kstar 3) c hc 62
    (gd Ω ℓ 62 (by decide) (by decide) (by omega) (weightCondition62 Fact.out h83)) ι σ hnonzero
  refine ⟨ρ, ?_, ?_⟩
  · have hM : 2 * (discr (Kstar 3)).natAbs = 6 := calc
      _ = 2 * (-((3 : ℕ) : ℤ)).natAbs := by rw [(kstar 3 Nat.prime_three (by decide)).1]
      _ = _ := by decide
    simpa only [hM] using hadm
  · rw [targetTraceAtInertProbe Ω (Kstar 3) c 62 q w A σ hl hA hσ
      (eisensteinKstarProbeNorm q hq w)] at ht
    exact ht

/-- The Gaussian probe gives the corresponding near trace above the same bound. -/
theorem gaussianStrictProbeAbove83
    (pointwise : OneCharU_s)
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (h83 : 83 < ℓ)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ)
    (w : HeightOneSpectrum (𝓞 GaussianField))
    [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
    (A : ValuationSubring Ω) (σ : G GaussianField Ω)
    (hl : (ℓ : 𝓞 GaussianField) ∉ w.asIdeal) (hA : IsPlaceOver A w)
    (hσ : IsFrob A (normV w) σ) (hnonzero : ¬ Vanish Ω ℓ c 62) :
    ∃ ρ : G GaussianField Ω →* GL (Fin 3) (Qbar ℓ),
      (Adm3U_s ι 62 2 ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι 62 8 ρ) ∧
      ‖(ρ σ).val.trace - (1 + (3 : Qbar ℓ) ^ 124 + ((3 : Qbar ℓ) ^ 124)⁻¹)‖ < 1 := by
  obtain ⟨ρ, hadm, htrace⟩ := smallTraceWitnessOfStrictSelmerClass pointwise Ω GaussianField c hc 62
    (gaussianGdAbove83 Ω ℓ h83) ι σ hnonzero
  refine ⟨ρ, ?_, ?_⟩
  · simpa [gaussianDiscriminant] using hadm
  · rw [gaussianTargetTrace62 Ω c w A σ hl hA hσ] at htrace
    exact htrace

#print axioms eisensteinStrictProbeAbove83
#print axioms gaussianStrictProbeAbove83

end K124
