import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

namespace K124

/-- The cocycle is a coboundary on the decomposition subgroup when a
Frobenius lift has nontrivial character and is central modulo inertia. -/
theorem coboundaryFromCentralElement {G F : Type*} [Group G] [Field F]
    (D I : Subgroup G) (χ : G → F) (z : G → F)
    (hz : ∀ g h, z (g * h) = z g + χ g * z h)
    (hI : ∀ g ∈ I, z g = 0 ∧ χ g = 1)
    (τ : G) (hτ : χ τ ≠ 1)
    (comm : ∀ g ∈ D, τ⁻¹ * g * τ * g⁻¹ ∈ I) :
    ∃ m : F, ∀ g ∈ D, z g = χ g * m - m := by
  refine ⟨z τ / (χ τ - 1), ?_⟩
  intro g hg
  let k := τ⁻¹ * g * τ * g⁻¹
  have hkg : g * τ = τ * (k * g) := by dsimp [k]; group
  obtain ⟨hkZero, hkChar⟩ := hI k (comm g hg)
  have hzswap : z (g * τ) = z (τ * g) := by
    rw [hkg, hz τ (k * g), hz k g, hkZero, hkChar, zero_add, one_mul, ← hz τ g]
  rw [hz g τ, hz τ g] at hzswap
  field_simp [sub_ne_zero.mpr hτ]
  linear_combination -hzswap

#print axioms coboundaryFromCentralElement

end K124
