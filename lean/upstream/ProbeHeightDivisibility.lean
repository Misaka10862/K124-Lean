import UnitaryProbeHeightCounts
import Mathlib.Data.Matrix.Mul

/-! Divisibility properties behind the three local height cases. -/

namespace K124.UnitaryNeighbors

open Matrix

variable {R : Type*} [CommRing R]

/-- Both probe thresholds can be checked using a coordinate specified modulo the square. -/
theorem rowDivisibility_of_congruent_coord (q x y u u' : R)
    (h : q ^ 2 ∣ u' - u) {k : ℕ} (hk : k ≤ 2) :
    q ^ k ∣ x + y * u ↔ q ^ k ∣ x + y * u' := by
  have hDiff := dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow q hk) h) y
  have hEq : x + y * u' = (x + y * u) + y * (u' - u) := by ring
  rw [hEq]
  constructor
  · exact fun he => dvd_add he hDiff
  · intro he
    simpa only [add_sub_cancel_right] using dvd_sub he hDiff

/-- A scaled integral inverse bounds the minimum divisibility of a primitive image by two. -/
theorem primitive_image_not_divisible_cube [IsDomain R] (q : R) (hq : q ≠ 0) (hn : ¬ IsUnit q)
    (M N : Matrix (Fin 3) (Fin 3) R) (hInv : N * M = q ^ 2 • 1)
    (x : Fin 3 → R) (hx : x 0 = 1) : ¬ ∀ i, q ^ 3 ∣ (M *ᵥ x) i := by
  intro h
  choose y hy using h
  have hVec : M *ᵥ x = q ^ 3 • y := funext hy
  have hScale : q ^ 2 • x = q ^ 3 • (N *ᵥ y) := by
    calc
      _ = (q ^ 2 • (1 : Matrix (Fin 3) (Fin 3) R)) *ᵥ x := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = N *ᵥ (M *ᵥ x) := by rw [← hInv, Matrix.mulVec_mulVec]
      _ = _ := by rw [hVec, Matrix.mulVec_smul]
  have hZero := congrFun hScale (0 : Fin 3)
  change q ^ 2 * x 0 = q ^ 3 * (N *ᵥ y) 0 at hZero
  rw [hx, mul_one, show q ^ 3 = q ^ 2 * q by ring, mul_assoc] at hZero
  have hOne := mul_left_cancel₀ (pow_ne_zero 2 hq) ((mul_one (q ^ 2)).trans hZero)
  exact hn (isUnit_of_dvd_one ⟨(N *ᵥ y) 0, hOne⟩)

#print axioms rowDivisibility_of_congruent_coord
#print axioms primitive_image_not_divisible_cube

end K124.UnitaryNeighbors
