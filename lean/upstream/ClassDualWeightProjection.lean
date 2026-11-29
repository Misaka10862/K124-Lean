import EquivariantClassDual

namespace K124

open scoped BigOperators

/-- If the indicated character has no eigenvectors, it has no
equivariant functionals either. The averaging sum is taken in the
actual representation, using its finite group of operators. -/
theorem equivariantFunctionalEqZeroOfZeroWeightSpace
    {G F V : Type*} [Group G] [Fintype G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) (χ : G →* Fˣ) (hCard : (Fintype.card G : F) ≠ 0)
    (hZero : ∀ v : V, (∀ g, ρ g v = (χ g : F) • v) → v = 0)
    (f : V →ₗ[F] F) (hf : ∀ g v, f (ρ g v) = (χ g : F) * f v) : f = 0 := by
  classical
  ext v
  let w : V := ∑ a : G, ((χ a : F)⁻¹ : F) • ρ a v
  have hw (g : G) : ρ g w = (χ g : F) • w := by
    calc
      ρ g w = ∑ a : G, ((χ a : F)⁻¹ : F) • ρ (g * a) v := by
        simp [w, map_sum, map_smul, map_mul, LinearEquiv.mul_apply]
      _ = ∑ a : G, (χ g : F) • (((χ (g * a) : F)⁻¹ : F) • ρ (g * a) v) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_smul]
        congr 1
        rw [map_mul χ, Units.val_mul]
        field_simp [(χ a).ne_zero, (χ g).ne_zero]
      _ = (χ g : F) • w := by
        rw [← Finset.smul_sum]
        exact congrArg (fun y : V => (χ g : F) • y)
          (Equiv.sum_comp (Equiv.mulLeft g) (fun a : G => ((χ a : F)⁻¹ : F) • ρ a v))
  have he : f w = (Fintype.card G : F) * f v := by
    have hs (a : G) :
        ((χ a : F)⁻¹ : F) • f (ρ a v) = f v := by
      rw [hf, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (χ a).ne_zero, one_mul]
    change f (∑ a : G, ((χ a : F)⁻¹ : F) • ρ a v) = _
    simp only [map_sum, map_smul, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hZero w hw, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hCard

#print axioms equivariantFunctionalEqZeroOfZeroWeightSpace

end K124
