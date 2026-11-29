import SelmerAtProbe
import Development.AutomorphicArithmetic.AutomorphicVarieties.BuildingsResidueChars.LevelTwistCyclotomicPow
import Development.AutomorphicArithmetic.AutomorphicVarieties.BuildingsResidueChars.MapTraceEqSumRootsOfCharpolyMap

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.GaloisCohomology
  ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.HV
  UpperTheory.V.Chr UpperTheory.V.Z.J
open scoped Pointwise

/-- When the level bound is two, all inertia characters in LevelAway are
trivial. The conclusion holds for any extension of the specified place. -/
theorem levelTwoUnramifiedAway {K Ω : Type} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {ℓ n : ℕ} [Fact ℓ.Prime]
    (ρ : G K Ω →* GL (Fin n) (Qbar ℓ)) (h : LevelAway ℓ 2 ρ)
    (w : HeightOneSpectrum (𝓞 K)) (hℓ : (ℓ : 𝓞 K) ∉ w.asIdeal)
    (B : ValuationSubring Ω) (hB : IsPlaceOver B w) :
    ∀ s ∈ Ine (F := K) B, ρ s = 1 := by
  obtain ⟨A, hA, χ, hχ, g, hg⟩ := h w hℓ
  have hU : ∀ s ∈ Ine (F := K) A, ρ s = 1 := by
    intro s hs
    have hc (i : Fin n) : χ i s = 1 := by
      apply hχ i s
      intro z hz
      have hsq : z ^ 2 = (1 : Ω) ^ 2 := by simpa using hz
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he <;> simp [he]
    have hg' : g * ρ s * g⁻¹ = 1 := by
      apply Units.ext
      rw [hg s hs]
      simp [hc]
    calc
      ρ s = g⁻¹ * (g * ρ s * g⁻¹) * g := by group
      _ = 1 := by rw [hg', mul_one, inv_mul_cancel]
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_isPlaceOver hB hA
  have hL : IsLift (RingEquiv.refl K) (σ⁻¹ : G K Ω).toRingEquiv :=
    fun x => AlgEquiv.commutes _ x
  have hmem : ∀ x : Ω, (σ⁻¹ : G K Ω).toRingEquiv x ∈ B ↔ x ∈ A := by
    intro x
    rw [← hσ, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  intro s hs
  have hconj : (σ⁻¹)⁻¹ * s * σ⁻¹ = conjGal hL s := by ext x; rfl
  have hI : (σ⁻¹)⁻¹ * s * σ⁻¹ ∈ Ine (F := K) A := by
    rw [hconj]
    exact conjGal_mem_Ine hL hmem hs
  have hc := hU _ hI
  rw [map_mul, map_mul, map_inv] at hc
  calc
    ρ s = ρ (σ⁻¹) * ((ρ (σ⁻¹))⁻¹ * ρ s * ρ (σ⁻¹)) * (ρ (σ⁻¹))⁻¹ := by group
    _ = 1 := by rw [hc, mul_one, mul_inv_cancel]

/-- The admissible rank-three twist has the shifted level and Hodge weights
used by the local-global comparison. -/
theorem admissibleRankThreeTwistedLevel62
    {K Ω : Type} [Field K] [NumberField K] [IsCMField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (h : Adm3U_s ι 62 2 ρ) :
    Level ℓ 2 ![(61 : ℤ), -1, -63] (tw ρ (cycBar K Ω ℓ)⁻¹) := by
  have hw := UpperTheory.level_twist_cyclotomic_pow K Ω ℓ 3 2
    ![(62 : ℤ), 0, -62] ρ (-1) h.toAdm3.level
  have hc : (cycBar K Ω ℓ ^ (-1 : ℤ)) = (cycBar K Ω ℓ)⁻¹ := by
    apply MonoidHom.ext
    intro g
    change cycBar K Ω ℓ g ^ (-1 : ℤ) = (cycBar K Ω ℓ g)⁻¹
    exact zpow_neg_one _
  rw [hc] at hw
  convert hw using 1
  funext i
  fin_cases i <;> norm_num

/-- At an unramified place the geometric trace of the untwisted
rank-three representation is the sum of normalized Satake eigenvalues. -/
theorem rankThreeGeometricTraceOfFrobEig
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (w : HeightOneSpectrum (𝓞 K)) (hl : (ℓ : 𝓞 K) ∉ w.asIdeal)
    (A : ValuationSubring Ω) (hA : IsPlaceOver A w) (σ : G K Ω)
    (hσ : IsFrob A (normV w) σ) (B : Multiset ℂˣ)
    (hEig : FrobEig ι (tw ρ (cycBar K Ω ℓ)⁻¹) w (algSat 3 (normV w) B)) :
    ι (ρ σ⁻¹).val.trace = (B.map fun b => (b : ℂ)).sum := by
  have hqNat : normV w ≠ 0 := by
    have hN : Ideal.absNorm w.asIdeal = normV w := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      rfl
    rw [← hN]
    intro hz
    exact w.ne_bot (Ideal.absNorm_eq_zero_iff.mp hz)
  have hq : (normV w : ℂ) ≠ 0 := by exact_mod_cast hqNat
  have hcyc : ((cycBar K Ω ℓ σ : (Qbar ℓ)ˣ) : Qbar ℓ) = (normV w : Qbar ℓ) := by
    change algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
      (((ReciprocityTheory.Gal.cycZ K Ω ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ]) = _
    rw [ReciprocityTheory.Gal.cycZ_of_isFrob hl hA hσ]
    simp
  have h := (UpperTheory.map_trace_eq_sum_roots_of_charpoly_map _ ι.toRingHom _).1 _
    ((hEig A hA).2 σ hσ)
  rw [tw_val, Matrix.trace_smul, MonoidHom.inv_apply, map_inv (cycBar K Ω ℓ),
    inv_inv, hcyc, smul_eq_mul, map_mul, map_natCast] at h
  have hExp : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  have hSat :
      algSat 3 (normV w) B =
        (B.map fun b => (b : ℂ)).map fun b => (normV w : ℂ) * b := by
    rw [algSat, hExp, Real.rpow_one, Complex.ofReal_natCast, Multiset.map_map]
    rfl
  rw [hSat, Multiset.sum_map_mul_left] at h
  simpa using mul_left_cancel₀ hq h

#print axioms levelTwoUnramifiedAway
#print axioms admissibleRankThreeTwistedLevel62
#print axioms rankThreeGeometricTraceOfFrobEig

end K124
