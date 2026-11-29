import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

namespace K124

open scoped BigOperators

/-- A nonzero weight eigenvector yields a weight-equivariant linear
functional when the finite acting group's order is invertible. -/
theorem existsEquivariantClassDual {G F V : Type*} [Group G] [Fintype G]
    [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) (χ : G →* Fˣ) (hCard : (Fintype.card G : F) ≠ 0)
    (v : V) (hv : v ≠ 0) (hEigen : ∀ g, ρ g v = (χ g : F) • v) :
    ∃ f : V →ₗ[F] F, f v = 1 ∧ ∀ g x, f (ρ g x) = (χ g : F) * f x := by
  classical
  obtain ⟨a, ha⟩ := Module.Projective.exists_dual_eq_one F hv
  let f : V →ₗ[F] F := (Fintype.card G : F)⁻¹ •
    ∑ g : G, ((χ g : F)⁻¹ : F) • (a.comp (ρ g).toLinearMap)
  have hEval (x : V) : f x = (Fintype.card G : F)⁻¹ * ∑ g : G, (χ g : F)⁻¹ * a (ρ g x) := by
    simp [f, LinearMap.sum_apply, smul_eq_mul]
  refine ⟨f, ?_, fun g x => ?_⟩
  · have hTerm (g : G) : (χ g : F)⁻¹ * a (ρ g v) = 1 := by
      rw [hEigen, map_smul, ha, smul_eq_mul, mul_one, inv_mul_cancel₀ (χ g).ne_zero]
    rw [hEval]
    simp_rw [hTerm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hCard]
  · have hTerm (t : G) : (χ t : F)⁻¹ * a (ρ t (ρ g x)) =
        (χ g : F) * ((χ (t * g) : F)⁻¹ * a (ρ (t * g) x)) := by
      rw [map_mul χ, Units.val_mul, map_mul ρ, LinearEquiv.mul_apply]
      field_simp [(χ t).ne_zero, (χ g).ne_zero]
    have hSum : (∑ t : G, (χ (t * g) : F)⁻¹ * a (ρ (t * g) x)) =
        ∑ t : G, (χ t : F)⁻¹ * a (ρ t x) :=
      Equiv.sum_comp (Equiv.mulRight g) (fun t => (χ t : F)⁻¹ * a (ρ t x))
    rw [hEval, hEval]
    simp_rw [hTerm]
    rw [← Finset.mul_sum, hSum]
    ring

#print axioms existsEquivariantClassDual

end K124
