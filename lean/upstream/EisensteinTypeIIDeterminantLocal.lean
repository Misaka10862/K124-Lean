import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.LevelKO

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V.Af
open private not_mem_of_not_dvd from
  Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.LevelKO

private theorem detOfTwoDimensionalFlag {Γ F : Type} [Group Γ] [Field F]
    (W : Γ →* GL (Fin 2) F) (D : Subgroup Γ) (κ : Fin 2 → D →* Fˣ)
    (hFlag : IsFlagOn W D κ) (s : D) : (W s).val.det = (κ 0 s : F) * (κ 1 s : F) := by
  obtain ⟨g, hg⟩ := hFlag
  rw [← Matrix.det_units_conj g (W s).val]
  change (g * W s * g⁻¹).val.det = _
  rw [Matrix.det_fin_two, (hg s).1 1 0 (by decide), mul_zero, sub_zero, (hg s).2 0, (hg s).2 1]

/-- At the coefficient prime the determinant of the actual level-six flag
is unramified because the two cyclotomic weights add to zero. -/
theorem levelSixDeterminantAtCoefficientPrime
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 6) (e : ℤ)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hLevel : LevelAt ℓ 6 ![e, -e] W)
    (w : HeightOneSpectrum (𝓞 ℚ)) (hw : (ℓ : 𝓞 ℚ) ∈ w.asIdeal) :
    ∃ A : ValuationSubring Ω, IsPlaceOver A w ∧
      ∀ s ∈ Ine (F := ℚ) A, (W s).val.det = 1 := by
  obtain ⟨A, hA, χ, κ, hχ, hFlag, hκ, _⟩ := hLevel w hw
  refine ⟨A, hA, fun s hs => ?_⟩
  let t : Dec (F := ℚ) A := ⟨s, (mem_Ine.mp hs).1⟩
  have hFix : ∀ z : Ω, z ^ 6 = 1 → s z = z :=
    UpperTheory.inertia_fixes_roots_of_unity_prime_to_residue_char ℚ Ω w A hA 6
      (not_mem_of_not_dvd hw hℓ) s hs
  have hχ' (i : Fin 2) : χ i s = 1 := hχ i s hFix
  change (W t.val).val.det = 1
  rw [detOfTwoDimensionalFlag W _ κ hFlag t, hκ 0 t hs, hκ 1 t hs]
  have hc0 : χ 0 (t : G ℚ Ω) = 1 := hχ' 0
  have hc1 : χ 1 (t : G ℚ Ω) = 1 := hχ' 1
  simp only [hc0, hc1, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]

private theorem fixesSixRootsOfFixesThreeRoots {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (s : G ℚ Ω) (h : ∀ z : Ω, z ^ 3 = 1 → s z = z) :
    ∀ z : Ω, z ^ 6 = 1 → s z = z := by
  intro z hz
  have hne : z ≠ 0 := by intro he; simp [he] at hz
  have h2 : s (z ^ 2) = z ^ 2 := h (z ^ 2) (by simpa only [← pow_mul] using hz)
  have hpow : (z ^ 3) ^ 2 = (1 : Ω) ^ 2 := by simpa only [← pow_mul, one_pow] using hz
  have h3 : s (z ^ 3) = z ^ 3 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpow with he | he <;> simp [he]
  have he : z ^ 3 / z ^ 2 = z := by
    apply (div_eq_iff (pow_ne_zero 2 hne)).2
    rw [pow_succ z 2, mul_comm]
  calc
    s z = s (z ^ 3 / z ^ 2) := by rw [he]
    _ = z ^ 3 / z ^ 2 := by rw [map_div₀, h3, h2]
    _ = z := he

theorem levelSixUnramifiedAwayFromThreeAndCoefficientPrime
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hLevel : LevelAway ℓ 6 W)
    (w : HeightOneSpectrum (𝓞 ℚ)) (h3 : (3 : 𝓞 ℚ) ∉ w.asIdeal) (hℓ : (ℓ : 𝓞 ℚ) ∉ w.asIdeal) :
    ∃ A : ValuationSubring Ω, IsPlaceOver A w ∧ ∀ s ∈ Ine (F := ℚ) A, W s = 1 := by
  obtain ⟨A, hA, χ, hχ, g, hg⟩ := hLevel w hℓ
  refine ⟨A, hA, fun s hs => ?_⟩
  have hFix := fixesSixRootsOfFixesThreeRoots s
    (UpperTheory.inertia_fixes_roots_of_unity_prime_to_residue_char ℚ Ω w A hA 3 h3 s hs)
  have h : g * W s * g⁻¹ = 1 := by
    apply Units.ext
    rw [hg s hs]
    have hχ' (i : Fin 2) : χ i s = 1 := hχ i s hFix
    simp [hχ']
  calc
    _ = g⁻¹ * (g * W s * g⁻¹) * g := by group
    _ = 1 := by rw [h, mul_one, inv_mul_cancel]

/-- At all rational places other than three, the determinant is trivial
on the corresponding inertia group. -/
theorem levelSixDeterminantUnramifiedOutsideThree
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 6) (e : ℤ)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hLevel : Level ℓ 6 ![e, -e] W)
    (w : HeightOneSpectrum (𝓞 ℚ)) (h3 : (3 : 𝓞 ℚ) ∉ w.asIdeal) :
    ∃ A : ValuationSubring Ω, IsPlaceOver A w ∧
      ∀ s ∈ Ine (F := ℚ) A, (W s).val.det = 1 := by
  by_cases hl : (ℓ : 𝓞 ℚ) ∈ w.asIdeal
  · exact levelSixDeterminantAtCoefficientPrime hℓ e W hLevel.above w hl
  · obtain ⟨A, hA, h⟩ := levelSixUnramifiedAwayFromThreeAndCoefficientPrime W hLevel.away w h3 hl
    exact ⟨A, hA, fun s hs => by rw [h s hs]; simp⟩

#print axioms levelSixDeterminantAtCoefficientPrime
#print axioms levelSixUnramifiedAwayFromThreeAndCoefficientPrime
#print axioms levelSixDeterminantUnramifiedOutsideThree

end K124
