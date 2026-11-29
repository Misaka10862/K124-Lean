import EisensteinTypeIIThreeInertia

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V.Af

open private vQ from Development.AutomorphicArithmetic.AutomorphicVarieties.CharacterLevelBounds.PlacesQ
open private not_mem_of_not_dvd from
  Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.LevelKO
open private detOfTwoDimensionalFlag fixesSixRootsOfFixesThreeRoots from EisensteinTypeIIDeterminantLocal

noncomputable section

open scoped Matrix

private theorem killsMuDetOfWeightZero
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (D : G ℚ Ω →* (Qbar ℓ)ˣ) (hD : IsCycWt ℓ 0 D) :
    ∃ N : ℕ, N ≠ 0 ∧ KillsMu N D := by
  obtain ⟨N, χ, hN, hχ, h⟩ := hD
  refine ⟨N, by omega, fun s hs => ?_⟩
  rw [h, MonoidHom.mul_apply, MonoidHom.zpow_apply, zpow_zero, one_mul]
  exact hχ s hs

/-- The ratio of finite cyclotomic characters that agree on one inertia
group over each rational prime is trivial. -/
theorem cyclotomicCharactersEqualOfFiniteInertia
    {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [CommGroup C]
    (D E : G ℚ Ω →* C) {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0)
    (hD : KillsMu M D) (hE : KillsMu N E)
    (hI : ∀ p : ℕ, p.Prime → ∃ A : ValuationSubring Ω, A.valuation (p : Ω) < 1 ∧
      ∀ s ∈ Ine (F := ℚ) A, D s = E s) : D = E := by
  have hRatio : KillsMu (M * N) (D / E) := by
    intro s hs
    rw [MonoidHom.div_apply, hD s (fun z hz => hs z (by rw [pow_mul, hz, one_pow])),
      hE s (fun z hz => hs z (by rw [Nat.mul_comm M N, pow_mul, hz, one_pow])), div_one]
  have hTriv := cyclotomicCharacterTrivialOfAllFiniteInertia (D / E) (mul_ne_zero hM hN) hRatio
    (fun p hp => by
      obtain ⟨A, hA, h⟩ := hI p hp
      exact ⟨A, hA, fun s hs => by rw [MonoidHom.div_apply, h s hs, div_self']⟩)
  exact MonoidHom.ext fun s => div_eq_one.mp (hTriv s)

private theorem determinantOnTwoDimensionalDiagonal
    {Γ F : Type} [Group Γ] [Field F] (W : Γ →* GL (Fin 2) F)
    (H : Subgroup Γ) (χ : Fin 2 → Γ →* Fˣ) (hχ : IsDiagOn W H χ) (s : Γ) (hs : s ∈ H) :
    (Matrix.GeneralLinearGroup.det.comp W) s = (χ 0 * χ 1) s := by
  apply Units.ext
  change (W s).val.det = (χ 0 s : F) * (χ 1 s : F)
  obtain ⟨g, hg⟩ := hχ
  rw [← Matrix.det_units_conj g (W s).val]
  change (g * W s * g⁻¹).val.det = _
  rw [hg s hs, Matrix.det_diagonal, Fin.prod_univ_two]

private theorem valuationNatLtOneOfPlaceOver
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (p : ℕ) {w : HeightOneSpectrum (𝓞 ℚ)} (hw : (p : 𝓞 ℚ) ∈ w.asIdeal)
    (A : ValuationSubring Ω) (hA : IsPlaceOver A w) : A.valuation (p : Ω) < 1 := by
  simpa using (hA (p : 𝓞 ℚ)).2 hw

/-- For opposite weights, the determinant is trivial at the coefficient
prime when the finite part of the flag is prime to that prime. -/
theorem rankTwoDeterminantTrivialAtCoefficientPrime
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ M : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ M) (e : ℤ)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hLevel : LevelAt ℓ M ![e, -e] W)
    (w : HeightOneSpectrum (𝓞 ℚ)) (hw : (ℓ : 𝓞 ℚ) ∈ w.asIdeal) :
    ∃ A : ValuationSubring Ω, IsPlaceOver A w ∧
      ∀ s ∈ Ine (F := ℚ) A, (Matrix.GeneralLinearGroup.det.comp W) s = 1 := by
  obtain ⟨A, hA, χ, κ, hχ, hFlag, hκ, _⟩ := hLevel w hw
  refine ⟨A, hA, fun s hs => ?_⟩
  let t : Dec (F := ℚ) A := ⟨s, Ine_le_Dec A hs⟩
  have hFix := UpperTheory.inertia_fixes_roots_of_unity_prime_to_residue_char ℚ Ω w A hA M
    (not_mem_of_not_dvd hw hℓ) s hs
  have hχ' (i : Fin 2) : χ i (t : G ℚ Ω) = 1 := hχ i s hFix
  apply Units.ext
  change (W t.val).val.det = 1
  rw [detOfTwoDimensionalFlag W _ κ hFlag t, hκ 0 t hs, hκ 1 t hs]
  simp only [hχ', mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]

/-- Recover the global determinant from its inertia at the only prime
where the prescribed roots of unity can ramify. -/
theorem rankTwoDeterminantOfSingleRamifiedInertia
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ M p₀ : ℕ} [Fact ℓ.Prime] (hM : M ≠ 0) (hℓ : ¬ ℓ ∣ M) (e : ℤ)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hLevel : Level ℓ M ![e, -e] W)
    (hD : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (η : G ℚ Ω →* (Qbar ℓ)ˣ) (hη : KillsMu M η)
    (A₀ : ValuationSubring Ω) (hA₀ : A₀.valuation (p₀ : Ω) < 1)
    (hLocal : ∀ s ∈ Ine (F := ℚ) A₀, (Matrix.GeneralLinearGroup.det.comp W) s = η s)
    (hOther : ∀ (p : ℕ), p.Prime → p ≠ p₀ →
      ∀ (w : HeightOneSpectrum (𝓞 ℚ)), (p : 𝓞 ℚ) ∈ w.asIdeal →
      ∀ A : ValuationSubring Ω, IsPlaceOver A w →
      ∀ s ∈ Ine (F := ℚ) A, ∀ z : Ω, z ^ M = 1 → s z = z) :
    Matrix.GeneralLinearGroup.det.comp W = η := by
  obtain ⟨N, hN, hKill⟩ := killsMuDetOfWeightZero _ hD
  refine cyclotomicCharactersEqualOfFiniteInertia _ _ hN hM hKill hη fun p hp => ?_
  rcases eq_or_ne p p₀ with rfl | hp₀
  · exact ⟨A₀, hA₀, hLocal⟩
  letI : Fact p.Prime := ⟨hp⟩
  let w := vQ p
  have hw : (p : 𝓞 ℚ) ∈ w.asIdeal := Ideal.mem_span_singleton_self _
  have hVal (A : ValuationSubring Ω) (hA : IsPlaceOver A w) : A.valuation (p : Ω) < 1 := by
    simpa using (hA (p : 𝓞 ℚ)).2 hw
  by_cases hAt : (ℓ : 𝓞 ℚ) ∈ w.asIdeal
  · obtain ⟨A, hA, h⟩ := rankTwoDeterminantTrivialAtCoefficientPrime hℓ e W hLevel.above w hAt
    exact ⟨A, hVal A hA, fun s hs => (h s hs).trans (hη s (hOther p hp hp₀ w hw A hA s hs)).symm⟩
  · obtain ⟨A, hA, χ, hχ, hDiag⟩ := hLevel.away w hAt
    refine ⟨A, hVal A hA, fun s hs => ?_⟩
    have hFix := hOther p hp hp₀ w hw A hA s hs
    rw [determinantOnTwoDimensionalDiagonal W _ χ hDiag s hs, MonoidHom.mul_apply,
      hχ 0 s hFix, hχ 1 s hFix, one_mul, hη s hFix]

private theorem levelSixRootsFixedAwayFromThree
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (w : HeightOneSpectrum (𝓞 ℚ))
    (hw : (p : 𝓞 ℚ) ∈ w.asIdeal) (A : ValuationSubring Ω) (hA : IsPlaceOver A w)
    (s : G ℚ Ω) (hs : s ∈ Ine (F := ℚ) A) : ∀ z : Ω, z ^ 6 = 1 → s z = z := by
  letI : Fact p.Prime := ⟨hp⟩
  have hNot3 : ¬ p ∣ 3 := fun h => (Nat.dvd_prime Nat.prime_three).mp h |>.elim hp.ne_one hp3
  exact fixesSixRootsOfFixesThreeRoots s
    (UpperTheory.inertia_fixes_roots_of_unity_prime_to_residue_char ℚ Ω w A hA 3
      (not_mem_of_not_dvd hw hNot3) s hs)

/-- The determinant of the actual Eisenstein Type II witness factors
through the sixth roots. -/
theorem eisensteinTypeIIDeterminantKillsSix
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 6)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hLevel : Level ℓ 6 ![(62 : ℤ), -62] W)
    (hD : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W)) :
    KillsMu 6 (Matrix.GeneralLinearGroup.det.comp W) := by
  letI : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩
  let w := vQ 3
  have hw : (3 : 𝓞 ℚ) ∈ w.asIdeal := Ideal.mem_span_singleton_self _
  have hNot : ¬ 3 ∣ ℓ := by
    intro h
    rcases (Nat.dvd_prime (Fact.out : ℓ.Prime)).mp h with h1 | h3
    · norm_num at h1
    · exact hℓ (h3 ▸ (by decide : 3 ∣ 6))
  obtain ⟨A, hA, χ, hχ, hDiag⟩ := hLevel.away w (not_mem_of_not_dvd hw hNot)
  have hA3 := valuationNatLtOneOfPlaceOver 3 hw A hA
  let η := χ 0 * χ 1
  have hη : KillsMu 6 η := fun s hs => by change χ 0 s * χ 1 s = 1; rw [hχ 0 s hs, hχ 1 s hs, one_mul]
  have he := rankTwoDeterminantOfSingleRamifiedInertia (by decide : (6 : ℕ) ≠ 0) hℓ 62 W hLevel hD
    η hη A hA3 (determinantOnTwoDimensionalDiagonal W _ χ hDiag) levelSixRootsFixedAwayFromThree
  exact he.symm ▸ hη

private def swapTwoBasis (F : Type) [Field F] : GL (Fin 2) F where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem diagRankTwoSwap {Γ F : Type} [Group Γ] [Field F]
    (W : Γ →* GL (Fin 2) F) (H : Subgroup Γ) (χ : Fin 2 → Γ →* Fˣ)
    (hχ : IsDiagOn W H χ) : IsDiagOn W H ![χ 1, χ 0] := by
  obtain ⟨g, hg⟩ := hχ
  let S := swapTwoBasis F
  refine ⟨S * g, fun s hs => ?_⟩
  rw [show S * g * W s * (S * g)⁻¹ = S * (g * W s * g⁻¹) * S⁻¹ by group,
    Units.val_mul, Units.val_mul, hg s hs]
  change !![0, 1; 1, 0] * Matrix.diagonal (fun i => (χ i s : F)) * !![0, 1; 1, 0] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]

/-- The ordered inertia characters of the Eisenstein witness at three
are the trivial character and its global determinant. -/
theorem eisensteinTypeIIMixedInertia
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 6)
    (ι : Qbar ℓ ≃+* ℂ) (f : Newform 125) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    (hIrr : IsIrr W) (hLevel : Level ℓ 6 ![(62 : ℤ), -62] W)
    (hD : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))))
    (w : HeightOneSpectrum (𝓞 ℚ)) (hw : (3 : 𝓞 ℚ) ∈ w.asIdeal) (hAway : (ℓ : 𝓞 ℚ) ∉ w.asIdeal) :
    ∃ A : ValuationSubring Ω, IsPlaceOver A w ∧
      IsDiagOn W (Ine (F := ℚ) A) ![1, Matrix.GeneralLinearGroup.det.comp W] ∧
      ∃ s ∈ Ine (F := ℚ) A, (W s).val.det = -1 := by
  obtain ⟨A, χ, hA, hχ, hDiag, s, hs, hCase⟩ :=
    weight125TypeIIInertiaAtThreeCharacters hℓ ι f W hIrr hLevel hD hAtt w hw hAway
  have hA3 := valuationNatLtOneOfPlaceOver 3 hw A hA
  let η := χ 0 * χ 1
  have hη : KillsMu 6 η := fun t ht => by change χ 0 t * χ 1 t = 1; rw [hχ 0 t ht, hχ 1 t ht, one_mul]
  have he := rankTwoDeterminantOfSingleRamifiedInertia (by decide : (6 : ℕ) ≠ 0) hℓ 62 W hLevel hD
    η hη A hA3 (determinantOnTwoDimensionalDiagonal W _ χ hDiag) levelSixRootsFixedAwayFromThree
  have hVal : (W s).val.det = (χ 0 s : Qbar ℓ) * (χ 1 s : Qbar ℓ) :=
    congrArg Units.val (DFunLike.congr_fun he s)
  rcases hCase with ⟨hTriv, hNeg⟩ | ⟨hTriv, hNeg⟩
  · have hOne : χ 0 = 1 := MonoidHom.ext hTriv
    have hD' : Matrix.GeneralLinearGroup.det.comp W = χ 1 := by
      apply MonoidHom.ext
      intro t
      simpa [η, MonoidHom.mul_apply, hTriv t] using DFunLike.congr_fun he t
    have hχ' : χ = (![1, χ 1] : Fin 2 → G ℚ Ω →* (Qbar ℓ)ˣ) := by
      funext i
      fin_cases i <;> simp [hOne]
    refine ⟨A, hA, ?_, s, hs, ?_⟩
    · rw [hD']
      rwa [hχ'] at hDiag
    · rw [hVal, hTriv s, Units.val_one, one_mul, hNeg]
  · have hOne : χ 1 = 1 := MonoidHom.ext hTriv
    have hD' : Matrix.GeneralLinearGroup.det.comp W = χ 0 := by
      apply MonoidHom.ext
      intro t
      simpa [η, MonoidHom.mul_apply, hTriv t] using DFunLike.congr_fun he t
    refine ⟨A, hA, ?_, s, hs, ?_⟩
    · simpa only [hD', hOne] using diagRankTwoSwap W _ χ hDiag
    · rw [hVal, hTriv s, Units.val_one, mul_one, hNeg]

#print axioms cyclotomicCharactersEqualOfFiniteInertia
#print axioms rankTwoDeterminantTrivialAtCoefficientPrime
#print axioms rankTwoDeterminantOfSingleRamifiedInertia
#print axioms eisensteinTypeIIDeterminantKillsSix
#print axioms eisensteinTypeIIMixedInertia

end

end K124
