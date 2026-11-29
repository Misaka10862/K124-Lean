import RankThreeCuspidalPacketData
import UnramifiedCharactersClassNumberOne
import Mathlib.LinearAlgebra.Matrix.Block

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af
  UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Chr UpperTheory.V.Z.J
open scoped Matrix Pointwise

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

private theorem determinantOfFlag {G F : Type} [Group G] [Field F] {n : ℕ}
    (ρ : G →* GL (Fin n) F) (D : Subgroup G) (κ : Fin n → D →* Fˣ)
    (hFlag : IsFlagOn ρ D κ) (s : D) :
    Matrix.GeneralLinearGroup.det (ρ s) = ∏ i, κ i s := by
  obtain ⟨g, hg⟩ := hFlag
  apply Units.ext
  change (ρ s).val.det = _
  rw [← Matrix.det_units_conj g (ρ s).val]
  change (g * ρ s * g⁻¹).val.det = _
  have hTri : (g * ρ s * g⁻¹).val.IsUpperTriangular :=
    fun i j hij => (hg s).1 i j hij
  rw [Matrix.det_of_isUpperTriangular hTri]
  simp only [(hg s).2]
  exact (map_prod (Units.coeHom F) (fun i : Fin n => κ i s) Finset.univ).symm

private theorem determinantTrivialOnLevelTwoInertiaAtCoefficientPrime
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [IsAlgClosure K Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (hAt : LevelAt ℓ 2 ![(62 : ℤ), 0, -62] ρ)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (ℓ : 𝓞 K) ∈ w.asIdeal) :
    ∃ A : ValuationSubring Ω, IsPlaceOver A w ∧
      ∀ s ∈ Ine (F := K) A, Matrix.GeneralLinearGroup.det (ρ s) = 1 := by
  obtain ⟨A, hA, χ, κ, hχ, hFlag, hκ, _⟩ := hAt w hw
  refine ⟨A, hA, fun s hs => ?_⟩
  have hFix (z : Ω) (hz : z ^ 2 = 1) : s z = z := by
    have he : z ^ 2 = (1 : Ω) ^ 2 := by simpa using hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he <;> simp [he]
  have hχ' (i : Fin 3) : χ i s = 1 := hχ i s hFix
  let t : Dec (F := K) A := ⟨s, (mem_Ine.mp hs).1⟩
  change Matrix.GeneralLinearGroup.det (ρ t.val) = 1
  rw [determinantOfFlag ρ _ κ hFlag t, Fin.prod_univ_three,
    hκ 0 t hs, hκ 1 t hs, hκ 2 t hs]
  have hc (i : Fin 3) : χ i (t : G K Ω) = 1 := hχ' i
  simp only [hc, mul_one, show (![62, 0, -62] : Fin 3 → ℤ) 0 = 62 by decide,
    show (![62, 0, -62] : Fin 3 → ℤ) 1 = 0 by decide,
    show (![62, 0, -62] : Fin 3 → ℤ) 2 = -62 by decide, zpow_zero, one_mul, mul_one]
  rw [← zpow_add, show (62 : ℤ) + (-62) = 0 by decide, zpow_zero]

private theorem determinantTrivialOnLevelTwoInertia
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [IsAlgClosure K Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (h : Level ℓ 2 ![(62 : ℤ), 0, -62] ρ)
    (B : ValuationSubring Ω) (s : G K Ω) (hs : s ∈ Ine (F := K) B) :
    Matrix.GeneralLinearGroup.det (ρ s) = 1 := by
  by_cases hB : B = ⊤
  · rw [(places K Ω ℓ B).2.1 hB |>.1, Subgroup.mem_bot] at hs
    rw [hs, map_one, map_one]
  obtain ⟨w, hw⟩ := (places K Ω ℓ B).1 hB
  by_cases hℓ : (ℓ : 𝓞 K) ∈ w.asIdeal
  · obtain ⟨A, hA, hdet⟩ :=
      determinantTrivialOnLevelTwoInertiaAtCoefficientPrime ρ h.above w hℓ
    obtain ⟨σ, hσ⟩ := exists_smul_eq_of_isPlaceOver hw hA
    have hL : IsLift (RingEquiv.refl K) (σ⁻¹ : G K Ω).toRingEquiv :=
      fun x => AlgEquiv.commutes _ x
    have hmem : ∀ x : Ω, (σ⁻¹ : G K Ω).toRingEquiv x ∈ B ↔ x ∈ A := by
      intro x
      rw [← hσ, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      rfl
    have hconj : (σ⁻¹)⁻¹ * s * σ⁻¹ = conjGal hL s := by ext x; rfl
    have hI : (σ⁻¹)⁻¹ * s * σ⁻¹ ∈ Ine (F := K) A := by
      rw [hconj]
      exact conjGal_mem_Ine hL hmem hs
    have he := hdet _ hI
    simpa [map_mul, map_inv, mul_comm, mul_left_comm, mul_assoc] using he
  · rw [levelTwoUnramifiedAway ρ h.away w hℓ B hw s hs, map_one]

/-- The normalized rank-three representation has trivial determinant in
the two class-number-one auxiliary fields. -/
theorem rankThreeUntwistedDeterminantEqOne62
    {K Ω : Type} [Field K] [NumberField K] [IsCMField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hClass : classNumber K = 1) (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (h : Adm3U_s ι 62 2 ρ) (s : G K Ω) :
    Matrix.GeneralLinearGroup.det (ρ s) = 1 :=
  unramifiedCharacterEqOneOfClassNumberOne K Ω _ hClass
    (Matrix.GeneralLinearGroup.det.comp ρ)
    (Matrix.GeneralLinearGroup.continuous_det.comp h.toAdm3.level.cont)
    (determinantTrivialOnLevelTwoInertia ρ h.toAdm3.level) s

#print axioms rankThreeUntwistedDeterminantEqOne62

end K124
