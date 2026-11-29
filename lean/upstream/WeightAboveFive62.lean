import RationalCyclotomicResidue
import Mathlib.Tactic

namespace K124

open Formalism.ConjugateSelfDual ReciprocityTheory.Gal

/-- A prime coefficient greater than five meets the pointwise bound at weight 62. -/
theorem weightConditionAboveFive62 {ℓ : ℕ} (hp : ℓ.Prime) (hℓ : 5 < ℓ) :
    ¬ ℓ - 1 ∣ 2 * 62 := by
  intro hd
  have hle : ℓ - 1 ≤ 2 * 62 := Nat.le_of_dvd (by decide) hd
  have hBound : ℓ < 126 := by omega
  exact (by decide +kernel : ∀ n : Fin 126, 5 < n.val → n.val.Prime →
    ¬ n.val - 1 ∣ 2 * 62) ⟨ℓ, hBound⟩ hℓ hp hd

/-- The residual weight-62 character is nontrivial for every prime above five. -/
theorem residualCharacterNontrivialAboveFive62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 5 < ℓ) :
    ∃ g : Ω ≃ₐ[ℚ] Ω, residualSelmerCharacter Ω ℓ 62 g ≠ 1 := by
  have hUnit : ∃ a : (ZMod ℓ)ˣ, a ^ (62 : ℕ) ≠ 1 := by
    by_contra hNone
    have hAll (a : (ZMod ℓ)ˣ) : a ^ (62 : ℕ) = 1 := by
      by_contra hne
      exact hNone ⟨a, hne⟩
    have hd := (FiniteField.forall_pow_eq_one_iff (ZMod ℓ) 62).mp hAll
    rw [ZMod.card] at hd
    exact weightConditionAboveFive62 Fact.out hℓ (hd.trans (by decide))
  obtain ⟨a, ha⟩ := hUnit
  obtain ⟨g, hg⟩ := rationalCyclotomicResidue_surjective Ω ℓ a
  refine ⟨g, fun h => ?_⟩
  rw [residualSelmerCharacter_eq_residueTwist, hg] at h
  have hUnitEq : a ^ (-(62 : ℤ)) = 1 := Units.ext h
  rw [zpow_neg, inv_eq_one] at hUnitEq
  exact ha hUnitEq

#print axioms weightConditionAboveFive62
#print axioms residualCharacterNontrivialAboveFive62

end K124
