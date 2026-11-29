import TypeIIMixedWeilDeligne
import Development.AutomorphicArithmetic.AutomorphicVarieties.BuildingsResidueChars.InertiaFixesRootsOfUnityOfArtinCongruence

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands
  GlobalTheory.PRep GlobalTheory.SmGL UpperTheory.V.Af ValuativeRel

attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

/-- The mixed Weil characters give local multiplicative characters. The
first is unramified and the second is trivial on the principal units
congruent to one modulo the cyclotomic modulus. -/
theorem mixedWeilCharactersOfLocalArtin
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {w : HeightOneSpectrum (𝓞 F)} {A : ValuationSubring Ω} (h : IsPlaceOver A w)
    (hArt : GlobalTheory.Published.GlobalArtinReciprocity)
    (a : Weil h →* (w.adicCompletion F)ˣ) (ha : IsLocalArtin h a)
    (M : ℕ) (hM : 1 ≤ M) (η : G F Ω →* ℂˣ) (hη : KillsMu M η)
    (μ : Fin 2 → Weil h →* ℂˣ) (hSmooth : ∀ i, GlobalTheory.WeilDeligne.IsSmooth (μ i))
    (h₀ : ∀ s : Ine (F := F) A, μ 0 (ineIncl h s) = 1)
    (h₁ : ∀ s : Ine (F := F) A, μ 1 (ineIncl h s) = η (s : G F Ω)) :
    ∃ (χ₀ χ₁ : (w.adicCompletion F)ˣ →* ℂˣ), IsSmoothChar χ₀ ∧ IsSmoothChar χ₁ ∧
      μ 0 = χ₀.comp a ∧ μ 1 = χ₁.comp a ∧
      (∀ u : (w.adicCompletion F)ˣ, valuation (w.adicCompletion F) (u : w.adicCompletion F) = 1 → χ₀ u = 1) ∧
      ∀ u : (w.adicCompletion F)ˣ, valuation (w.adicCompletion F) (u : w.adicCompletion F) = 1 →
        valuation (w.adicCompletion F) ((u : w.adicCompletion F) - 1) ≤ valuation (w.adicCompletion F) (M : w.adicCompletion F) →
        χ₁ u = 1 := by
  obtain ⟨χ₀, hχ₀, hFact₀⟩ := ha.factor (μ 0) (hSmooth 0)
  obtain ⟨χ₁, hχ₁, hFact₁⟩ := ha.factor (μ 1) (hSmooth 1)
  have he₀ : μ 0 = χ₀.comp a := by first | exact hFact₀ | exact hFact₀.symm
  have he₁ : μ 1 = χ₁.comp a := by first | exact hFact₁ | exact hFact₁.symm
  refine ⟨χ₀, χ₁, hχ₀, hχ₁, he₀, he₁, ?_, ?_⟩
  · intro u hu
    obtain ⟨s, rfl⟩ := ha.surj u
    have hv : valuation (w.adicCompletion F) ((a s : w.adicCompletion F) - 1) ≤
        valuation (w.adicCompletion F) ((1 : ℕ) : w.adicCompletion F) := by
      rw [Nat.cast_one, map_one]
      exact Valuation.map_sub_le _ hu.le (by rw [map_one])
    obtain ⟨hs, _⟩ := UpperTheory.inertia_fixes_roots_of_unity_of_artin_congruence
      hArt F Ω w A h a ha 1 le_rfl s hu hv
    have hEq : ineIncl h ⟨s.val, hs⟩ = s := Subtype.ext rfl
    have e := h₀ ⟨s.val, hs⟩
    rwa [hEq, he₀] at e
  · intro u hu hv
    obtain ⟨s, rfl⟩ := ha.surj u
    obtain ⟨hs, hFix⟩ := UpperTheory.inertia_fixes_roots_of_unity_of_artin_congruence
      hArt F Ω w A h a ha M hM s hu hv
    have hEq : ineIncl h ⟨s.val, hs⟩ = s := Subtype.ext rfl
    have e := h₁ ⟨s.val, hs⟩
    rwa [hEq, he₁, hη s.val hFix] at e

#print axioms mixedWeilCharactersOfLocalArtin

end K124
