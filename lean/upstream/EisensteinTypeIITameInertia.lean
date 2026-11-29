import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.BlochKatoSelmerVanishes
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V.Af

noncomputable section

private def rootsSixAction {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ 6) (s : G ℚ Ω) : (ZMod 6)ˣ :=
  modularCyclotomicCharacter Ω hζ.card_rootsOfUnity s.toRingEquiv

private theorem rootsSixActionMul {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ 6) (s t : G ℚ Ω) :
    rootsSixAction hζ (s * t) = rootsSixAction hζ s * rootsSixAction hζ t :=
  map_mul (modularCyclotomicCharacter Ω hζ.card_rootsOfUnity) s.toRingEquiv t.toRingEquiv

private theorem fixesSixRootsOfTrivialAction {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ 6) (s : G ℚ Ω) (hs : rootsSixAction hζ s = 1) :
    ∀ z : Ω, z ^ 6 = 1 → s z = z := by
  intro z hz
  have hne : z ≠ 0 := by intro he; simp [he] at hz
  let u := Units.mk0 z hne
  have hu : u ∈ rootsOfUnity 6 Ω := by
    change u ^ 6 = 1
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change z ^ 6 = 1
    exact hz
  have h := modularCyclotomicCharacter.spec Ω hζ.card_rootsOfUnity s.toRingEquiv hu
  change s z = (z : Ω) ^ ((rootsSixAction hζ s : ZMod 6).val) at h
  have hOne : (1 : ZMod 6).val = 1 := by decide
  rw [hs, Units.val_one, hOne, pow_one] at h
  exact h

/-- The action on sixth roots of unity has exponent two, over the actual
algebraic closure used by the Type II representation. -/
theorem fixesSixRootsOfSquare {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (s : G ℚ Ω) : ∀ z : Ω, z ^ 6 = 1 → (s * s) z = z := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω 6
  apply fixesSixRootsOfTrivialAction hζ
  rw [rootsSixActionMul]
  exact (by decide : ∀ a : (ZMod 6)ˣ, a * a = 1) _

/-- A level-six Type II inertia character has order at most two. -/
theorem levelSixCharacterSquare {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Monoid C] (χ : G ℚ Ω →* C) (hχ : KillsMu 6 χ) (s : G ℚ Ω) : (χ s) ^ 2 = 1 := by
  rw [pow_two, ← map_mul]
  exact hχ (s * s) (fixesSixRootsOfSquare s)

theorem levelSixCharacterValue {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field C] (χ : G ℚ Ω →* Cˣ) (hχ : KillsMu 6 χ) (s : G ℚ Ω) :
    (χ s : C) = 1 ∨ (χ s : C) = -1 := by
  have h := congrArg (fun x : Cˣ => (x : C)) (levelSixCharacterSquare χ hχ s)
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_pow] using h

/-- A character through the sixth roots which is one on a nontrivial
cyclotomic action is already trivial. -/
theorem levelSixCharacterTrivialOfValueOne {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Group C] (χ : G ℚ Ω →* C) (hχ : KillsMu 6 χ) (s : G ℚ Ω)
    (hs : ¬ ∀ z : Ω, z ^ 6 = 1 → s z = z) (hValue : χ s = 1) : ∀ t, χ t = 1 := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω 6
  have hClass : ∀ a : (ZMod 6)ˣ, a = 1 ∨ a = -1 := by decide
  have hs' : rootsSixAction hζ s = -1 := (hClass _).resolve_left fun h =>
    hs (fixesSixRootsOfTrivialAction hζ s h)
  intro t
  rcases hClass (rootsSixAction hζ t) with h | h
  · exact hχ t (fixesSixRootsOfTrivialAction hζ t h)
  · have hinv : rootsSixAction hζ s⁻¹ = (rootsSixAction hζ s)⁻¹ :=
      map_inv (modularCyclotomicCharacter Ω hζ.card_rootsOfUnity) s.toRingEquiv
    have he : rootsSixAction hζ (s⁻¹ * t) = 1 := by
      rw [rootsSixActionMul, hinv, h, ← hs', inv_mul_cancel]
    simpa only [map_mul, map_inv, hValue, inv_one, one_mul] using
      hχ (s⁻¹ * t) (fixesSixRootsOfTrivialAction hζ _ he)

/-- On a place provided by the actual `LevelAway` condition, every inertia
matrix is an involution and its diagonal characters take values ±1. -/
theorem levelSixInertiaInvolutions {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    (hlevel : LevelAway ℓ 6 W) (w : HeightOneSpectrum (𝓞 ℚ))
    (hw : (ℓ : 𝓞 ℚ) ∉ w.asIdeal) :
    ∃ A : ValuationSubring Ω, IsPlaceOver A w ∧
      ∀ s ∈ Ine (F := ℚ) A, (W s) ^ 2 = 1 := by
  obtain ⟨A, hA, χ, hχ, g, hg⟩ := hlevel w hw
  refine ⟨A, hA, fun s hs => ?_⟩
  have hs2 := (Ine (F := ℚ) A).mul_mem hs hs
  have hW : g * W (s * s) * g⁻¹ = 1 := by
    apply Units.ext
    rw [hg (s * s) hs2]
    have hχ' (i : Fin 2) : χ i (s * s) = 1 := by
      rw [map_mul, ← pow_two]
      exact levelSixCharacterSquare (χ i) (hχ i) s
    simp [hχ']
  calc
    (W s) ^ 2 = W (s * s) := by rw [pow_two, map_mul]
    _ = g⁻¹ * (g * W (s * s) * g⁻¹) * g := by group
    _ = 1 := by rw [hW, mul_one, inv_mul_cancel]

#print axioms fixesSixRootsOfSquare
#print axioms levelSixCharacterValue
#print axioms levelSixCharacterTrivialOfValueOne
#print axioms levelSixInertiaInvolutions

end

end K124
