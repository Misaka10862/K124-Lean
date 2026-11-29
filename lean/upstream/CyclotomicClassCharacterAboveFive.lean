import SelmerFromCyclotomicClassCharacter
import ResidualSelmerKernelAboveFive
import Batteries.Tactic.OpenPrivate

namespace K124

set_option maxRecDepth 12000

set_option maxHeartbeats 5000000

set_option synthInstance.maxHeartbeats 200000

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GroundTheory.Global
  UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.SmallClassNumbers

open private cyclotomicRestrictionSurjective from SelmerFromCyclotomicClassCharacter

noncomputable section

variable (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
  (ℓ : ℕ) [Fact ℓ.Prime] (C : IntermediateField ℚ Ω)
  [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C]

local notation "Kern" => MonoidHom.ker (rationalCyclotomicResidue Ω ℓ)
local notation "H" => hilbertClassField C Ω

/-- An equivariant nonzero character of the cyclotomic ideal class group
gives a nonzero strict Selmer class in weight 62. Its equivariance is
expressed via inverse Artin reciprocity on the absolute cyclotomic kernel. -/
theorem notVanishOfCyclotomicClassCharacterAboveFive
    (hFive : 5 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (η : ClassGroup (𝓞 C) →* Multiplicative (ZMod ℓ))
    (ηnz : η ≠ 1)
    (hEquiv : ∀ (g : Ω ≃ₐ[ℚ] Ω) (h : Kern),
      (η (classOfCyclotomicKernel Ω ℓ C (conjugateInKernel (rationalCyclotomicResidue Ω ℓ) g h))).toAdd =
        residualSelmerCharacter Ω ℓ 62 g * (η (classOfCyclotomicKernel Ω ℓ C h)).toAdd) :
    ¬ Vanish Ω ℓ c 62 := by
  have : IsAlgClosure C Ω :=
    ⟨inferInstance, Algebra.IsAlgebraic.extendScalars (algebraMap ℚ C).injective⟩
  let f := η.comp (classOfCyclotomicKernel Ω ℓ C)
  have hCont : Continuous fun h : Kern => (f h).toAdd := by
    have hη : Continuous fun g : H ≃ₐ[C] H => (η ((hilbertClassFieldArtinEquiv C Ω).symm g)).toAdd :=
      continuous_of_discreteTopology
    exact hη.comp (continuousCyclotomicRestriction Ω ℓ C)
  obtain ⟨a, ha⟩ : ∃ a, η a ≠ 1 := by
    by_contra h
    apply ηnz
    ext a
    by_contra ha
    exact h ⟨a, ha⟩
  obtain ⟨h₀, hh₀⟩ := cyclotomicRestrictionSurjective Ω ℓ C a
  have hnz : (f h₀).toAdd ≠ 0 := by
    change η (classOfCyclotomicKernel Ω ℓ C h₀) ≠ 1
    rwa [hh₀]
  have hZero (h : Kern) (hh : (cyclotomicKernelAut Ω ℓ C h).restrictNormal H = 1) : (f h).toAdd = 0 := by
    change η ((hilbertClassFieldArtinEquiv C Ω).symm ((cyclotomicKernelAut Ω ℓ C h).restrictNormal H)) = 1
    rw [hh, map_one, map_one]
  refine notVanishOfCyclotomicKernelCharacterAboveFive Ω ℓ hFive c hc f hCont hEquiv ?_ ?_ h₀ hnz
  · intro A h hh
    exact hZero h (hilbertRestriction_eq_one_of_inertia C Ω ℓ A (cyclotomicKernelAut Ω ℓ C h) hh)
  · intro A hA h hh
    exact hZero h (hilbertRestriction_eq_one_above_cyclotomic_prime C Ω ℓ A hA
      (cyclotomicKernelAut Ω ℓ C h) hh)

#print axioms notVanishOfCyclotomicClassCharacterAboveFive

end

end K124
