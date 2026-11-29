import RationalCyclotomicResidue
import ResidualAtTwoArithmetic62
import CoboundaryFromCentralElement
import FrobeniusCentralModuloInertia
import Batteries.Tactic.OpenPrivate

namespace K124

noncomputable section

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.GaloisCohomology
  ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
  UpperTheory.V.SmallClassNumbers

open private vQ isPlaceOver_vQ from Development.AutomorphicArithmetic.AutomorphicVarieties.CharacterLevelBounds.PlacesQ

private def rationalTwoPlace : HeightOneSpectrum (𝓞 ℚ) :=
  @vQ 2 ⟨Nat.prime_two⟩

private theorem rationalTwoPlace_norm : normV rationalTwoPlace = 2 := by
  have hSpan : Ideal.span {((2 : ℕ) : ℤ)} =
      Ideal.map Rat.ringOfIntegersEquiv.toRingHom rationalTwoPlace.asIdeal := by
    change _ = Ideal.map _ (Ideal.span {((2 : ℕ) : 𝓞 ℚ)})
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  unfold normV
  rw [Nat.card_congr (Ideal.quotientEquiv rationalTwoPlace.asIdeal _
    Rat.ringOfIntegersEquiv hSpan).toEquiv]
  exact Int.card_ideal_quot 2

private theorem rationalTwoPlace_away {ℓ : ℕ} [Fact ℓ.Prime] (hLarge : 2 ^ 31 < ℓ) :
    (ℓ : 𝓞 ℚ) ∉ rationalTwoPlace.asIdeal := by
  change (ℓ : 𝓞 ℚ) ∉ Ideal.span {((2 : ℕ) : 𝓞 ℚ)}
  rw [Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast, map_natCast]
  intro h
  have hd : 2 ∣ ℓ := by exact_mod_cast h
  rcases (Nat.dvd_prime (Fact.out : ℓ.Prime)).mp hd with h | h <;> omega

private theorem rationalTwoPlace_below {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {A : ValuationSubring Ω} (hA : A.valuation (2 : Ω) < 1) :
    IsPlaceOver A rationalTwoPlace :=
  @isPlaceOver_vQ 2 ⟨Nat.prime_two⟩ Ω _ _ _ A hA

private theorem residualInertiaAtTwo {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hLarge : 2 ^ 31 < ℓ)
    {A : ValuationSubring Ω} (hA : A.valuation (2 : Ω) < 1)
    {g : Ω ≃ₐ[ℚ] Ω} (hg : g ∈ Ine (F := ℚ) A) :
    residualSelmerCharacter Ω ℓ 62 g = 1 := by
  have hPlace := rationalTwoPlace_below hA
  have hAway := rationalTwoPlace_away hLarge
  have hℓ : ¬ A.valuation (ℓ : Ω) < 1 := by
    intro h
    apply hAway
    apply (hPlace (ℓ : 𝓞 ℚ)).mp
    simpa only [map_natCast] using h
  have hCyc : cycZ ℚ Ω ℓ g = 1 :=
    MonoidHom.mem_ker.mp ((places ℚ Ω ℓ A).2.2.2 hℓ hg)
  rw [residualSelmerCharacter_eq_residueTwist]
  change residualTwistOnUnits ℓ 62
    (Units.map (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ).toMonoidHom (cycZ ℚ Ω ℓ g)) = 1
  rw [hCyc, map_one, map_one]

private theorem residualFrobeniusAtTwoNontrivial
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hLarge : 2 ^ 31 < ℓ)
    {A : ValuationSubring Ω} (hA : A.valuation (2 : Ω) < 1)
    {τ : Ω ≃ₐ[ℚ] Ω} (hFrob : IsFrob A 2 τ) :
    residualSelmerCharacter Ω ℓ 62 τ ≠ 1 := by
  have hF : IsFrob A (normV rationalTwoPlace) τ := by rwa [rationalTwoPlace_norm]
  have hCyc := cycZ_of_isFrob (rationalTwoPlace_away hLarge) (rationalTwoPlace_below hA) hF
  rw [rationalTwoPlace_norm] at hCyc
  let u := rationalCyclotomicResidue Ω ℓ τ
  have hu : u.val = 2 := by
    change PadicInt.toZMod (cycZ ℚ Ω ℓ τ).val = 2
    rw [hCyc]
    exact map_ofNat _ 2
  intro h
  rw [residualSelmerCharacter_eq_residueTwist] at h
  have hOne : u ^ (-(62 : ℤ)) = 1 := Units.ext h
  rw [zpow_neg, show (62 : ℤ) = (62 : ℕ) from rfl, zpow_natCast, inv_eq_one] at hOne
  exact twoPow62NotOneInResidue Fact.out hLarge (by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using
      congrArg (fun a : (ZMod ℓ)ˣ => a.val) hOne)

/-- In weight 62 the unramified residual cocycle is locally a coboundary at two. -/
theorem residualCoboundaryAtTwo62
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hLarge : 2 ^ 31 < ℓ)
    (z : (Ω ≃ₐ[ℚ] Ω) → ZMod ℓ)
    (hz : ∀ g h, z (g * h) = z g + residualSelmerCharacter Ω ℓ 62 g * z h)
    (hI : ∀ A : ValuationSubring Ω, ∃ m, ∀ g ∈ Ine (F := ℚ) A,
      z g = residualSelmerCharacter Ω ℓ 62 g * m - m)
    (A : ValuationSubring Ω) (hA : A.valuation (2 : Ω) < 1) :
    ∃ m, ∀ g ∈ Dec (F := ℚ) A, z g = residualSelmerCharacter Ω ℓ 62 g * m - m := by
  obtain ⟨τ, hτ⟩ := exists_isFrob (rationalTwoPlace_below hA)
  rw [rationalTwoPlace_norm] at hτ
  obtain ⟨m, hm⟩ := hI A
  refine coboundaryFromCentralElement (Dec (F := ℚ) A) (Ine (F := ℚ) A)
    (residualSelmerCharacter Ω ℓ 62) z hz (fun g hg => ?_) τ
    (residualFrobeniusAtTwoNontrivial hLarge hA hτ)
    (fun _ hg => frobeniusCentralModuloInertia hτ hg)
  have hgChar := residualInertiaAtTwo hLarge hA hg
  exact ⟨by rw [hm g hg, hgChar, one_mul, sub_self], hgChar⟩

/-- An everywhere inertia-trivial residual cohomology class that is locally
trivial at the coefficient prime survives in the actual strict Selmer group. -/
theorem notVanishOfResidualAtLarge62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hLarge : 2 ^ 31 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    [TopologicalSpace (ZMod ℓ)] [DiscreteTopology (ZMod ℓ)]
    (z : (Ω ≃ₐ[ℚ] Ω) → ZMod ℓ) (hzCont : Continuous z)
    (hz : ∀ g h, z (g * h) = z g + residualSelmerCharacter Ω ℓ 62 g * z h)
    (hEll : ∀ A : ValuationSubring Ω, A.valuation (ℓ : Ω) < 1 →
      ∃ m, ∀ g ∈ Dec (F := ℚ) A, z g = residualSelmerCharacter Ω ℓ 62 g * m - m)
    (hI : ∀ A : ValuationSubring Ω, ∃ m, ∀ g ∈ Ine (F := ℚ) A,
      z g = residualSelmerCharacter Ω ℓ 62 g * m - m)
    (g₀ : Ω ≃ₐ[ℚ] Ω) (hg₀ : z g₀ ≠ 0) (hgTriv : residualSelmerCharacter Ω ℓ 62 g₀ = 1) :
    ¬ Vanish Ω ℓ c 62 := by
  obtain ⟨i, hi, hRange, hAction⟩ := residualEmbedsInBaseSelmerCoefficients c hc
  obtain ⟨g₁, hg₁⟩ := residualCharacterNontrivialOfWeight Ω ℓ 62 (by decide) (by omega)
  have hLift (g : Ω ≃ₐ[ℚ] Ω) (m : ZMod ℓ)
      (h : z g = residualSelmerCharacter Ω ℓ 62 g * m - m) :
      i (z g) = chi Ω ℓ c 62 g • i m - i m := by
    rw [h, map_sub]
    congr 1
    let u : ℤ_[ℓ] := ((cycZ ℚ Ω ℓ g ^ (-(62 : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
    change i (PadicInt.toZMod u * m) = (algebraMap ℤ_[ℓ] c.O u) • i m
    rw [IsScalarTower.algebraMap_smul, hAction]
  refine notVanishOfLiftedResidualCocycle Ω ℓ 62 c i hi hRange hAction z hzCont hz ?_ ?_
    g₁ hg₁ g₀ hg₀ hgTriv
  · intro A hA
    have hLocal : ∃ m, ∀ g ∈ Dec (F := ℚ) A, z g = residualSelmerCharacter Ω ℓ 62 g * m - m := by
      by_cases h : A.valuation (ℓ : Ω) < 1
      · exact hEll A h
      · have hEq : A.valuation (ℓ : Ω) = 1 :=
          le_antisymm ((A.valuation_le_one_iff _).mpr (natCast_mem A ℓ)) (le_of_not_gt h)
        rw [Nat.cast_mul, map_mul, hEq, one_mul] at hA
        exact residualCoboundaryAtTwo62 hLarge z hz hI A hA
    obtain ⟨m, hm⟩ := hLocal
    exact ⟨i m, fun g hg => hLift g m (hm g hg)⟩
  · intro A
    obtain ⟨m, hm⟩ := hI A
    exact ⟨i m, fun g hg hgi => hLift g m (hm g ⟨hg, hgi⟩)⟩

#print axioms residualCoboundaryAtTwo62
#print axioms notVanishOfResidualAtLarge62

end

end K124
