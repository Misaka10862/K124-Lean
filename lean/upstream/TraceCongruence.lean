import SpectralAlgebra
import Mathlib.Analysis.Normed.Field.Basic

namespace K124

variable {F : Type*} [NormedField F]

private theorem scaledNormLtOne {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) :
    ‖x * y‖ < 1 := by
  rw [norm_mul]
  calc
    _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ < 1 := by simpa using hy

/-- A small Type II trace difference gives a small eigenvalue of the shifted
Hecke operator. Here x is q^(2e) and a is the original Hecke eigenvalue. -/
theorem typeIIShiftSmall (a η x : F) (hx : x ≠ 0) (hxn : ‖x‖ ≤ 1) (hη : η ^ 2 = 1)
    (htrace : ‖(1 + (a ^ 2 - 2 * η * x) / x) - (1 + x + x⁻¹)‖ < 1) :
    ‖a ^ 2 - (x + η) ^ 2‖ < 1 := by
  have hmul : x * ((a ^ 2 - 2 * η * x) / x) = a ^ 2 - 2 * η * x := by
    rw [mul_comm, div_mul_cancel₀ _ hx]
  have hshift : x * ((1 + (a ^ 2 - 2 * η * x) / x) - (1 + x + x⁻¹)) =
      a ^ 2 - (x + η) ^ 2 := by
    calc
      _ = x * ((a ^ 2 - 2 * η * x) / x) - (x * x + x * x⁻¹) := by ring
      _ = _ := by
        rw [hmul, mul_inv_cancel₀ hx]
        linear_combination hη
  rw [← hshift]
  exact scaledNormLtOne hxn htrace

/-- A small adjoint trace difference gives a small eigenvalue in at least one
of the two shifted Hecke operators. Here x is q^e. -/
theorem adjointShiftEitherSmall (a η x : F) (hη : η ≠ 0) (hx : x ≠ 0)
    (hnorm : ‖η * x‖ ≤ 1)
    (htrace : ‖((a ^ 2 / (η * x) - 2) ^ 2 - 1) - (1 + x ^ 2 + (x⁻¹) ^ 2)‖ < 1) :
    ‖a ^ 2 - η * (x + 1) ^ 2‖ < 1 ∨ ‖a ^ 2 + η * (x - 1) ^ 2‖ < 1 := by
  let s := a ^ 2 / (η * x) - 2
  let r := x + x⁻¹
  have hsq : r ^ 2 = 2 + x ^ 2 + (x⁻¹) ^ 2 := by
    dsimp [r]
    field_simp [hx]
    ring
  have hfactor : (s - r) * (s + r) =
      (s ^ 2 - 1) - (1 + x ^ 2 + (x⁻¹) ^ 2) := by
    linear_combination -hsq
  have hsmall : ‖s - r‖ * ‖s + r‖ < 1 := by
    rw [← norm_mul, hfactor]
    exact htrace
  have hprod : r * (η * x) = η * (x ^ 2 + 1) := by
    dsimp [r]
    field_simp [hx]
  have hs : s * (η * x) = a ^ 2 - 2 * (η * x) := by
    dsimp [s]
    rw [sub_mul, div_mul_cancel₀ _ (mul_ne_zero hη hx)]
  have hsub : (η * x) * (s - r) = a ^ 2 - η * (x + 1) ^ 2 := by
    calc
      _ = s * (η * x) - r * (η * x) := by ring
      _ = _ := by rw [hs, hprod]; ring
  have hadd : (η * x) * (s + r) = a ^ 2 + η * (x - 1) ^ 2 := by
    calc
      _ = s * (η * x) + r * (η * x) := by ring
      _ = _ := by rw [hs, hprod]; ring
  by_cases hleft : ‖s - r‖ < 1
  · exact Or.inl (hsub ▸ scaledNormLtOne hnorm hleft)
  · have hright : ‖s + r‖ < 1 := by
      by_contra h
      exact (not_le_of_gt hsmall) (one_le_mul_of_one_le_of_one_le
        (le_of_not_gt hleft) (le_of_not_gt h))
    exact Or.inr (hadd ▸ scaledNormLtOne hnorm hright)

/-- A small unitary trace difference gives a small eigenvalue of the scaled,
shifted distance-two operator in weight 62. -/
theorem unitaryShiftSmall62 (q z A : F) (hq : q ≠ 0) (hqn : ‖q ^ 124‖ ≤ 1)
    (hA : A = q ^ 2 * (z + z⁻¹) + (q - 1))
    (htrace : ‖(z + 1 + z⁻¹) - (1 + q ^ 124 + (q ^ 124)⁻¹)‖ < 1) :
    ‖q ^ 122 * A - (q ^ 248 + (q - 1) * q ^ 122 + 1)‖ < 1 := by
  have hpow : q ^ 122 * q ^ 2 = q ^ 124 := by rw [← pow_add]
  have hscale : q ^ 122 * A = q ^ 124 * (z + z⁻¹) + (q - 1) * q ^ 122 := by
    rw [hA, ← hpow]
    ring
  have hshift :
      q ^ 248 + (q - 1) * q ^ 122 + 1 =
        q ^ 124 * (q ^ 124 + (q ^ 124)⁻¹) + (q - 1) * q ^ 122 := by
    rw [mul_add, mul_inv_cancel₀ (pow_ne_zero _ hq), ← pow_add]
    ring
  have hdiff :
      q ^ 122 * A - (q ^ 248 + (q - 1) * q ^ 122 + 1) =
        q ^ 124 * ((z + 1 + z⁻¹) - (1 + q ^ 124 + (q ^ 124)⁻¹)) := by
    rw [hscale, hshift]
    ring
  rw [hdiff]
  exact scaledNormLtOne hqn htrace

#print axioms typeIIShiftSmall
#print axioms adjointShiftEitherSmall
#print axioms unitaryShiftSmall62

end K124
