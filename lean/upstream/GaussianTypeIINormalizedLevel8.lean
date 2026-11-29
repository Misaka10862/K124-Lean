import TypeIIRationalDeterminants
import TypeIIQuadraticTwistAtProbe
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.UnlGap

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V.Af
open private vQ from Development.AutomorphicArithmetic.AutomorphicVarieties.CharacterLevelBounds.PlacesQ
open private not_mem_of_not_dvd from
  Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.LevelKO
open private quadraticTwistContinuous quadraticTwistPreservesDet from TypeIIQuadraticTwistAtProbe
open private determinantOnTwoDimensionalDiagonal valuationNatLtOneOfPlaceOver from TypeIIRationalDeterminants

noncomputable section

private theorem primeNotDvdEightOfNeTwo {p : ℕ} (hp : p.Prime) (h : p ≠ 2) : ¬ p ∣ 8 := by
  intro hd
  have hPow : p ∣ (2 : ℕ) ^ 3 := hd
  have h₂ : p ∣ 2 := hp.dvd_of_dvd_pow hPow
  exact (Nat.dvd_prime Nat.prime_two).mp h₂ |>.elim hp.ne_one h

theorem levelEightCyclotomicCharacterSquare
    {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Monoid C]
    (χ : G ℚ Ω →* C) (hχ : KillsMu 8 χ) (g : G ℚ Ω) : χ g ^ 2 = 1 := by
  rw [pow_two, ← map_mul]
  apply hχ
  intro z hz
  have h : UpperTheory.V.B1.cycN ℚ Ω 8 (g * g) = 1 := by
    rw [map_mul]
    exact (by decide : ∀ a : (ZMod 8)ˣ, a * a = 1) _
  have hAct := ((UpperTheory.V.B1.cycN_eq_iff ℚ Ω 8 (g * g) 1).mp h) z hz
  simpa only [Units.val_one, show (1 : ZMod 8).val = 1 by decide, pow_one] using hAct

private theorem isContinuousFiniteCyclotomicCharacter
    {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Group C]
    [TopologicalSpace C] [IsTopologicalGroup C] (χ : G ℚ Ω →* C) {M : ℕ}
    (hM : M ≠ 0) (hχ : KillsMu M χ) : Continuous χ := by
  apply continuous_of_continuousAt_one χ (continuousAt_def.mpr ?_)
  intro U hU
  have h1 : (1 : G ℚ Ω) ∈ χ.ker := (χ.ker).one_mem
  refine Filter.mem_of_superset ((cyclotomicCharacterKernelIsOpen χ hM hχ).mem_nhds h1)
    (fun g hg => ?_)
  change χ g ∈ U
  rw [MonoidHom.mem_ker.mp hg, ← map_one χ]
  exact mem_of_mem_nhds hU

private theorem conjugateTwistMatrix {Γ F : Type} [Group Γ] [Field F] {n : ℕ}
    (r : Γ →* GL (Fin n) F) (χ : Γ →* Fˣ) (g : GL (Fin n) F) (s : Γ) :
    (g * tw r χ s * g⁻¹ : GL (Fin n) F).val = (χ s : F) • (g * r s * g⁻¹ : GL (Fin n) F).val := by
  simp only [Units.val_mul, tw_val, Matrix.mul_smul, Matrix.smul_mul]

private theorem diagTwistOfDiag {Γ F : Type} [Group Γ] [Field F] {n : ℕ}
    (r : Γ →* GL (Fin n) F) (H : Subgroup Γ) (χ : Fin n → Γ →* Fˣ) (η : Γ →* Fˣ)
    (hχ : IsDiagOn r H χ) : IsDiagOn (tw r η) H (fun i => η * χ i) := by
  obtain ⟨g, hg⟩ := hχ
  refine ⟨g, fun s hs => ?_⟩
  rw [conjugateTwistMatrix, hg s hs]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, MonoidHom.mul_apply, Units.val_mul,
      smul_eq_mul]
  · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]

private theorem killsMuMul {Ω C : Type} [Field Ω] [Algebra ℚ Ω] [CommMonoid C]
    {M : ℕ} (χ η : G ℚ Ω →* C) (hχ : KillsMu M χ) (hη : KillsMu M η) :
    KillsMu M (χ * η) := by
  intro g hg
  rw [MonoidHom.mul_apply, hχ g hg, hη g hg, one_mul]

/-- A finite twist at the prescribed level keeps the flag. When the two
weights have no gap of one, the no-adjacent-characters clause follows
from the weight test, so a new crystalline comparison is unnecessary. -/
theorem rankTwoLevelOfFiniteQuadraticTwist
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {ℓ M : ℕ} [Fact ℓ.Prime]
    (hM : 1 ≤ M) (m : Fin 2 → ℤ) (hGap : ∀ i j, m i ≠ m j + 1)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hLevel : Level ℓ M m W)
    (η : G ℚ Ω →* (Qbar ℓ)ˣ) (hη : KillsMu M η) : Level ℓ M m (tw W η) := by
  refine ⟨quadraticTwistContinuous W hLevel.cont η (isContinuousFiniteCyclotomicCharacter η (by omega) hη),
    fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨A, hA, χ, hχ, hDiag⟩ := hLevel.away w hw
    exact ⟨A, hA, fun i => η * χ i, fun i => killsMuMul η (χ i) hη (hχ i),
      diagTwistOfDiag W _ χ η hDiag⟩
  · obtain ⟨A, hA, χ, κ, hχ, ⟨g, hg⟩, hκ, _⟩ := hLevel.above w hw
    let χ' := fun i => η * χ i
    let κ' := fun i => η.comp (Dec (F := ℚ) A).subtype * κ i
    have hχ' : ∀ i, KillsMu M (χ' i) := fun i => killsMuMul η (χ i) hη (hχ i)
    have hFlag : IsFlagOn (tw W η) (Dec (F := ℚ) A) κ' := by
      refine ⟨g, fun s => ⟨fun i j hij => ?_, fun i => ?_⟩⟩
      · change (g * tw W η (s : G ℚ Ω) * g⁻¹).val i j = 0
        rw [conjugateTwistMatrix, Matrix.smul_apply, (hg s).1 i j hij, smul_zero]
      · change (g * tw W η (s : G ℚ Ω) * g⁻¹).val i i = (η (s : G ℚ Ω) : Qbar ℓ) * (κ i s : Qbar ℓ)
        rw [conjugateTwistMatrix, Matrix.smul_apply, (hg s).2 i, smul_eq_mul]
    have hAct (i : Fin 2) (s : Dec (F := ℚ) A) (hs : (s : G ℚ Ω) ∈ Ine (F := ℚ) A) :
        κ' i s = cycBar ℚ Ω ℓ s ^ m i * χ' i s := by
      change η (s : G ℚ Ω) * κ i s = cycBar ℚ Ω ℓ s ^ m i * (η (s : G ℚ Ω) * χ i s)
      rw [hκ i s hs, mul_left_comm]
    have hFull : FlagAt M m (tw W η) A κ' := ⟨χ', hχ', hFlag, hAct⟩
    exact ⟨A, hA, χ', κ', hχ', hFlag, hAct,
      Or.inl (UpperTheory.V.Lev.unlGap ℚ Ω ℓ 2 M hM m (tw W η) w hw A hA κ' hFull hGap)⟩

private theorem levelEightRootsFixedAtOddPrime
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) (w : HeightOneSpectrum (𝓞 ℚ))
    (hw : (p : 𝓞 ℚ) ∈ w.asIdeal) (A : ValuationSubring Ω) (hA : IsPlaceOver A w)
    (s : G ℚ Ω) (hs : s ∈ Ine (F := ℚ) A) : ∀ z : Ω, z ^ 8 = 1 → s z = z := by
  letI : Fact p.Prime := ⟨hp⟩
  exact UpperTheory.inertia_fixes_roots_of_unity_prime_to_residue_char ℚ Ω w A hA 8
    (not_mem_of_not_dvd hw (primeNotDvdEightOfNeTwo hp hp₂)) s hs

/-- The actual Gaussian Type II representation admits a quadratic twist
whose inertia at 2 is the direct sum of the trivial character and its
global determinant. The twist preserves the two weights and level data. -/
theorem gaussianTypeIIMixedInertiaOfQuadraticTwist
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] (hOdd : 2 < ℓ)
    (ι : Qbar ℓ ≃+* ℂ) (f : Newform 125) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    (hIrr : IsIrr W) (hLevel : Level ℓ 8 ![(62 : ℤ), -62] W)
    (hD : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ))))) :
    ∃ η : G ℚ Ω →* (Qbar ℓ)ˣ, KillsMu 8 η ∧ Continuous η ∧ (∀ s, η s ^ 2 = 1) ∧
      IsIrr (tw W η) ∧ Level ℓ 8 ![(62 : ℤ), -62] (tw W η) ∧
      Matrix.GeneralLinearGroup.det.comp (tw W η) = Matrix.GeneralLinearGroup.det.comp W ∧
      KillsMu 8 (Matrix.GeneralLinearGroup.det.comp W) ∧
      ∃ (w : HeightOneSpectrum (𝓞 ℚ)) (A : ValuationSubring Ω), (2 : 𝓞 ℚ) ∈ w.asIdeal ∧ IsPlaceOver A w ∧
        IsDiagOn (tw W η) (Ine (F := ℚ) A) ![1, Matrix.GeneralLinearGroup.det.comp W] ∧
        ∃ s ∈ Ine (F := ℚ) A, (W s).val.det = -1 := by
  letI : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  let w := vQ 2
  let D := Matrix.GeneralLinearGroup.det.comp W
  have hw : (2 : 𝓞 ℚ) ∈ w.asIdeal := Ideal.mem_span_singleton_self _
  have hNot : ¬ 2 ∣ ℓ := fun hd => (Nat.dvd_prime (Fact.out : ℓ.Prime)).mp hd |>.elim (by decide) (by omega)
  have hℓ : ¬ ℓ ∣ 8 := primeNotDvdEightOfNeTwo Fact.out (by omega)
  obtain ⟨A, hA, χ, hχ, hDiag⟩ := hLevel.away w (not_mem_of_not_dvd hw hNot)
  have hA₂ : A.valuation ((2 : ℕ) : Ω) < 1 := valuationNatLtOneOfPlaceOver 2 hw A hA
  have hDetOfLocal (ξ : G ℚ Ω →* (Qbar ℓ)ˣ) (hξ : KillsMu 8 ξ)
      (hLoc : ∀ s ∈ Ine (F := ℚ) A, D s = ξ s) : D = ξ :=
    rankTwoDeterminantOfSingleRamifiedInertia (by decide : (8 : ℕ) ≠ 0) hℓ 62 W hLevel hD
      ξ hξ A hA₂ hLoc levelEightRootsFixedAtOddPrime
  have hη := hχ 0
  have hSq := levelEightCyclotomicCharacterSquare (χ 0) hη
  have hDet : D = χ 0 * χ 1 := hDetOfLocal _ (killsMuMul (χ 0) (χ 1) hη (hχ 1))
    (determinantOnTwoDimensionalDiagonal W _ χ hDiag)
  have hKill : KillsMu 8 D := hDet.symm ▸ killsMuMul (χ 0) (χ 1) hη (hχ 1)
  have hChars : (fun i => χ 0 * χ i) = (![1, D] : Fin 2 → G ℚ Ω →* (Qbar ℓ)ˣ) := by
    funext i
    fin_cases i
    · change χ 0 * χ 0 = 1
      exact MonoidHom.ext fun s => (pow_two (χ 0 s)).symm.trans (hSq s)
    · exact hDet.symm
  have hMixed := diagTwistOfDiag W _ χ (χ 0) hDiag
  rw [hChars] at hMixed
  have hNontriv : ∃ s ∈ Ine (F := ℚ) A, D s ≠ 1 := by
    by_contra! hTriv
    have hOne := hDetOfLocal 1 (fun _ _ => rfl) hTriv
    obtain ⟨g, hg⟩ := weight125NewformDeterminantMinusOne ι f W hLevel.cont hIrr hD hAtt
    have he := congrArg Units.val (DFunLike.congr_fun hOne g)
    change (W g).val.det = 1 at he
    rw [hg] at he
    norm_num at he
  obtain ⟨s, hs, hne⟩ := hNontriv
  have hDs := congrArg (fun a : (Qbar ℓ)ˣ => (a : Qbar ℓ)) (levelEightCyclotomicCharacterSquare D hKill s)
  simp only [Units.val_pow_eq_pow_val, Units.val_one] at hDs
  have hMinus : (W s).val.det = -1 := by
    have hVal : (D s : Qbar ℓ) = 1 ∨ (D s : Qbar ℓ) = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hDs)
    exact hVal.resolve_left fun h => hne (Units.ext h)
  exact ⟨χ 0, hη, isContinuousFiniteCyclotomicCharacter _ (by decide) hη, hSq,
    (UpperTheory.isIrr_twist_and_repIso_of_twist_repIso _ _ 2 (χ 0)).1 W hIrr,
    rankTwoLevelOfFiniteQuadraticTwist (by decide) ![62, -62] (by decide) W hLevel (χ 0) hη,
    quadraticTwistPreservesDet W (χ 0) hSq, hKill, w, A, hw, hA, hMixed, s, hs, hMinus⟩

#print axioms levelEightCyclotomicCharacterSquare
#print axioms rankTwoLevelOfFiniteQuadraticTwist
#print axioms gaussianTypeIIMixedInertiaOfQuadraticTwist

end

end K124
