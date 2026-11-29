import Formalism.SatakeDualWeyl.Statement
import Mathlib.NumberTheory.Padics.Hensel

namespace K124

open Matrix Polynomial Formalism.UG
open scoped Matrix

private def hermDot3 {R : Type} [CommRing R] (σ : R →+* R) (x y : Fin 3 → R) : R :=
  ∑ i, σ (x i) * y i

private theorem hermDot3_flip {R : Type} [CommRing R] (σ : R →+* R) (hσ : ∀ t, σ (σ t) = t)
    (x y : Fin 3 → R) : hermDot3 σ y x = σ (hermDot3 σ x y) := by
  simp only [hermDot3, map_sum, map_mul, hσ, mul_comm]

private def cross3 {R : Type} [CommRing R] (x y : Fin 3 → R) : Fin 3 → R :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private theorem cross3_hermDot {R : Type} [CommRing R] (σ : R →+* R) (hσ : ∀ t, σ (σ t) = t)
    (x y : Fin 3 → R) :
    let z i := σ (cross3 x y i)
    hermDot3 σ x z = 0 ∧ hermDot3 σ y z = 0 ∧
      hermDot3 σ z z = hermDot3 σ x x * hermDot3 σ y y - hermDot3 σ x y * hermDot3 σ y x := by
  dsimp only
  simp [hermDot3, cross3, Fin.sum_univ_three, hσ]
  constructor
  · ring
  · constructor <;> ring

/-- Antidiagonal Gram matrix with units on the antidiagonal. -/
def antiHermitianGram3 (R : Type) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 1; 0, 1, 0; 1, 0, 0]

private theorem antiHermitianGram3_sq {R : Type} [CommRing R] :
    antiHermitianGram3 R * antiHermitianGram3 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiHermitianGram3, Matrix.mul_apply, Fin.sum_univ_three]

/-- An integral hyperbolic pair in the rank-three standard lattice
gives an integral basis with Gram matrix minus the antidiagonal form.
The conjugate cross product gives the complement without choosing a
norm representative or dividing by two in the lattice. -/
theorem integralBasisOfHyperbolicPair3 {R : Type} [CommRing R] (σ : R →+* R)
    (hσ : ∀ t, σ (σ t) = t) (x y : Fin 3 → R)
    (hx : hermDot3 σ x x = 0) (hy : hermDot3 σ y y = 0) (hxy : hermDot3 σ x y = 1) :
    ∃ T : GL (Fin 3) R, cT σ T.val * T.val = -antiHermitianGram3 R := by
  let z : Fin 3 → R := fun i => σ (cross3 x y i)
  have hyx : hermDot3 σ y x = 1 := by rw [hermDot3_flip σ hσ x y, hxy, map_one]
  obtain ⟨hxz, hyz, hzz⟩ := cross3_hermDot σ hσ x y
  change hermDot3 σ x z = 0 at hxz
  change hermDot3 σ y z = 0 at hyz
  change hermDot3 σ z z = _ at hzz
  rw [hx, hy, hxy, hyx, zero_mul, one_mul, zero_sub] at hzz
  have hzx : hermDot3 σ z x = 0 := by rw [hermDot3_flip σ hσ x z, hxz, map_zero]
  have hzy : hermDot3 σ z y = 0 := by rw [hermDot3_flip σ hσ y z, hyz, map_zero]
  let col : Fin 3 → (Fin 3 → R) := ![-x, z, y]
  let B : Matrix (Fin 3) (Fin 3) R := (Matrix.of col)ᵀ
  have hEntry (i j : Fin 3) : (cT σ B * B) i j = hermDot3 σ (col i) (col j) := rfl
  have hNegLeft (a b : Fin 3 → R) : hermDot3 σ (-a) b = -hermDot3 σ a b := by
    simp [hermDot3, Finset.sum_neg_distrib]
  have hNegRight (a b : Fin 3 → R) : hermDot3 σ a (-b) = -hermDot3 σ a b := by
    simp [hermDot3, Finset.sum_neg_distrib]
  have hGram : cT σ B * B = -antiHermitianGram3 R := by
    ext i j
    rw [hEntry]
    fin_cases i <;> fin_cases j <;>
      simp [col, antiHermitianGram3, hNegLeft, hNegRight, hx, hy, hxy, hyx, hzz, hxz, hyz, hzx, hzy]
  let D := -antiHermitianGram3 R * cT σ B
  have hLeft : D * B = 1 := by
    change (-antiHermitianGram3 R * cT σ B) * B = 1
    rw [Matrix.mul_assoc, hGram, neg_mul_neg, antiHermitianGram3_sq]
  exact ⟨⟨B, D, mul_eq_one_comm.1 hLeft, hLeft⟩, hGram⟩

/-- The Gaussian calculation uses an odd denominator and integral
vectors even over the dyadic ring. -/
theorem gaussianIntegralBasis3 {R : Type} [CommRing R] (σ : R →+* R) (hσ : ∀ t, σ (σ t) = t)
    (i a d : R) (hi : i ^ 2 = -1) (hci : σ i = -i) (ha : a ^ 2 = -7) (hca : σ a = a)
    (hd : 5 * d = 1) (hcd : σ d = d) :
    ∃ T : GL (Fin 3) R, cT σ T.val * T.val = -antiHermitianGram3 R := by
  let x : Fin 3 → R := ![1, a + 2 * i, 1 + i]
  let c := (2 + i) * d
  let y : Fin 3 → R := ![c - d, -(d * (a + 2 * i)), c - d * (1 + i)]
  have hx : hermDot3 σ x x = 0 := by
    simp [hermDot3, x, Fin.sum_univ_three, map_ofNat, hci, hca]
    linear_combination ha - 5 * hi
  have hxy : hermDot3 σ x y = 1 := by
    simp [hermDot3, x, y, c, Fin.sum_univ_three, map_ofNat, hci, hca]
    linear_combination -(d * ha) + 4 * (d * hi) + hd
  have hy : hermDot3 σ y y = 0 := by
    simp [hermDot3, y, c, Fin.sum_univ_three, map_ofNat, hci, hca, hcd]
    linear_combination d ^ 2 * ha - 5 * d ^ 2 * hi
  exact integralBasisOfHyperbolicPair3 σ hσ x y hx hy hxy

/-- At the Eisenstein ramified place the half of the partner's norm is
integral, giving the corresponding explicit hyperbolic basis. -/
theorem eisensteinIntegralBasis3 {R : Type} [CommRing R] (σ : R →+* R) (hσ : ∀ t, σ (σ t) = t)
    (a d : R) (ha : a ^ 2 = -2) (hca : σ a = a) (hd : 2 * d = 1) (hcd : σ d = d) :
    ∃ T : GL (Fin 3) R, cT σ T.val * T.val = -antiHermitianGram3 R := by
  let x : Fin 3 → R := ![1, 1, a]
  let y : Fin 3 → R := ![1 - d, -d, -(d * a)]
  have hx : hermDot3 σ x x = 0 := by
    simp [hermDot3, x, Fin.sum_univ_three, hca]
    linear_combination ha
  have hxy : hermDot3 σ x y = 1 := by
    simp [hermDot3, x, y, Fin.sum_univ_three, hca]
    linear_combination -d * ha
  have hy : hermDot3 σ y y = 0 := by
    simp [hermDot3, y, Fin.sum_univ_three, hca, hcd]
    linear_combination d ^ 2 * ha - hd
  exact integralBasisOfHyperbolicPair3 σ hσ x y hx hy hxy

/-- Hensel's lemma supplies the Gaussian integral scalar by lifting
the simple root of (X^2+X+2) modulo two. -/
theorem exists_padicIntTwoSquareEqNegSeven [Fact (2 : ℕ).Prime] : ∃ a : ℤ_[2], a ^ 2 = -7 := by
  let f : Polynomial ℤ := X ^ 2 + X + C 2
  have hEval : f.aeval (0 : ℤ_[2]) = 2 := by simp [f, map_ofNat]
  have hDeriv : f.derivative.aeval (0 : ℤ_[2]) = 1 := by simp [f, pow_two, derivative_mul]
  have hv : ‖f.aeval (0 : ℤ_[2])‖ < ‖f.derivative.aeval (0 : ℤ_[2])‖ ^ 2 := by
    rw [hEval, hDeriv, norm_one, one_pow]
    exact (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_refl _)
  obtain ⟨t, ht, _⟩ := hensels_lemma hv
  have ht' : t ^ 2 + t + 2 = 0 := by simpa [f, map_ofNat] using ht
  exact ⟨2 * t + 1, by linear_combination 4 * ht'⟩

theorem exists_padicIntThreeSquareEqNegTwo [Fact (3 : ℕ).Prime] : ∃ a : ℤ_[3], a ^ 2 = -2 := by
  let f : Polynomial ℤ := X ^ 2 + C 2
  have hEval : f.aeval (1 : ℤ_[3]) = 3 := by norm_num [f, map_ofNat]
  have hDeriv : f.derivative.aeval (1 : ℤ_[3]) = 2 := by simp [f, pow_two, derivative_mul] <;> ring
  have hTwo : ‖(2 : ℤ_[3])‖ = 1 := le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => by
    have h' : ‖((2 : ℤ) : ℤ_[3])‖ < 1 := by exact_mod_cast h
    exact (by decide : ¬ (3 : ℤ) ∣ 2) ((PadicInt.norm_int_lt_one_iff_dvd _).1 h'))
  have hv : ‖f.aeval (1 : ℤ_[3])‖ < ‖f.derivative.aeval (1 : ℤ_[3])‖ ^ 2 := by
    rw [hEval, hDeriv, hTwo, one_pow]
    exact (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_refl _)
  obtain ⟨t, ht, _⟩ := hensels_lemma hv
  refine ⟨t, ?_⟩
  have ht' : t ^ 2 + 2 = 0 := by simpa [f, map_ofNat] using ht
  linear_combination ht'

private theorem padicIntInverseOfNotDvd {p : ℕ} [Fact p.Prime] (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    ∃ d : ℤ_[p], (n : ℤ_[p]) * d = 1 := by
  have h : ‖(n : ℤ_[p])‖ = 1 := le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h =>
    hn ((PadicInt.norm_int_lt_one_iff_dvd n).1 h))
  exact isUnit_iff_exists_inv.1 (PadicInt.isUnit_iff.2 h)

/-- The Gaussian basis uses the integral (2)-adic scalar in any
integral extension whose conjugation fixes the base. -/
theorem gaussianIntegralBasisOfPadicMap3 {R : Type} [CommRing R] [Fact (2 : ℕ).Prime]
    (σ : R →+* R) (hσ : ∀ t, σ (σ t) = t)
    (j : ℤ_[2] →+* R) (hj : ∀ t, σ (j t) = j t)
    (i : R) (hi : i ^ 2 = -1) (hci : σ i = -i) :
    ∃ T : GL (Fin 3) R, cT σ T.val * T.val = -antiHermitianGram3 R := by
  obtain ⟨a, ha⟩ := exists_padicIntTwoSquareEqNegSeven
  obtain ⟨d, hd⟩ := padicIntInverseOfNotDvd (p := 2) 5 (by decide)
  exact gaussianIntegralBasis3 σ hσ i (j a) (j d) hi hci
    (by simpa [map_ofNat] using congrArg j ha) (hj a) (by simpa [map_ofNat] using congrArg j hd) (hj d)

theorem eisensteinIntegralBasisOfPadicMap3 {R : Type} [CommRing R] [Fact (3 : ℕ).Prime]
    (σ : R →+* R) (hσ : ∀ t, σ (σ t) = t)
    (j : ℤ_[3] →+* R) (hj : ∀ t, σ (j t) = j t) :
    ∃ T : GL (Fin 3) R, cT σ T.val * T.val = -antiHermitianGram3 R := by
  obtain ⟨a, ha⟩ := exists_padicIntThreeSquareEqNegTwo
  obtain ⟨d, hd⟩ := padicIntInverseOfNotDvd (p := 3) 2 (by decide)
  exact eisensteinIntegralBasis3 σ hσ (j a) (j d)
    (by simpa [map_ofNat] using congrArg j ha) (hj a) (by simpa [map_ofNat] using congrArg j hd) (hj d)

#print axioms integralBasisOfHyperbolicPair3
#print axioms gaussianIntegralBasis3
#print axioms eisensteinIntegralBasis3
#print axioms exists_padicIntTwoSquareEqNegSeven
#print axioms exists_padicIntThreeSquareEqNegTwo
#print axioms gaussianIntegralBasisOfPadicMap3
#print axioms eisensteinIntegralBasisOfPadicMap3

end K124
