import UnitaryInertWittBasis

/-! Lift the exact reference coordinates used by the three height histograms. -/

namespace K124.UnitaryNeighbors

open Polynomial

private theorem liftMonicQuadraticAtSquare {p : ℕ} [Fact p.Prime]
    (a b c : ℤ_[p]) (ha : (p : ℤ_[p]) ^ 2 ∣ a ^ 2 + b * a + c)
    (hd : ¬ (p : ℤ_[p]) ∣ 2 * a + b) :
    ∃ y : ℤ_[p], y ^ 2 + b * y + c = 0 ∧ (p : ℤ_[p]) ^ 2 ∣ y - a := by
  let f : Polynomial ℤ_[p] := X ^ 2 + C b * X + C c
  have hEval (x : ℤ_[p]) : f.aeval x = x ^ 2 + b * x + c := by simp [f]
  have hDeriv : f.derivative.aeval a = 2 * a + b := by
    simp [f, pow_two, derivative_mul] <;> ring
  have hDerivNorm : ‖2 * a + b‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt fun h => hd ((PadicInt.norm_lt_one_iff_dvd _).mp h))
  have hDiv : (p : ℤ_[p]) ∣ a ^ 2 + b * a + c := by
    obtain ⟨d, hd⟩ := ha
    exact ⟨(p : ℤ_[p]) * d, by rw [hd, pow_two, mul_assoc]⟩
  have hHensel : ‖f.aeval a‖ < ‖f.derivative.aeval a‖ ^ 2 := by
    rw [hEval, hDeriv, hDerivNorm, one_pow]
    exact (PadicInt.norm_lt_one_iff_dvd _).mpr hDiv
  obtain ⟨y, hy, hyClose, _, _⟩ := hensels_lemma hHensel
  rw [hEval] at hy
  rw [hDeriv, hDerivNorm] at hyClose
  have hyDiv : (p : ℤ_[p]) ∣ y - a := (PadicInt.norm_lt_one_iff_dvd _).mp hyClose
  have hyUnit : IsUnit (y + a + b) := by
    by_contra hn
    have hs : (p : ℤ_[p]) ∣ y + a + b :=
      (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
    apply hd
    convert dvd_sub hs hyDiv using 1 <;> ring
  have hProd : (p : ℤ_[p]) ^ 2 ∣ (y - a) * (y + a + b) := by
    have hFactor : (y - a) * (y + a + b) = -(a ^ 2 + b * a + c) := by
      linear_combination hy
    rw [hFactor, dvd_neg]
    exact ha
  obtain ⟨u, hu⟩ := hyUnit
  obtain ⟨d, hd⟩ := hProd
  refine ⟨y, hy, d * (↑u⁻¹ : ℤ_[p]), ?_⟩
  have hInv : (y + a + b) * (↑u⁻¹ : ℤ_[p]) = 1 := by
    rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc
    y - a = ((y - a) * (y + a + b)) * (↑u⁻¹ : ℤ_[p]) := by rw [mul_assoc, hInv, mul_one]
    _ = (p : ℤ_[p]) ^ 2 * (d * ↑u⁻¹) := by rw [hd, mul_assoc]

private theorem liftIntegralQuadraticAtSquare {p : ℕ} [Fact p.Prime]
    (a b c : ℤ) (ha : (p : ℤ) ^ 2 ∣ a ^ 2 + b * a + c) (hd : ¬ (p : ℤ) ∣ 2 * a + b) :
    ∃ y : ℤ_[p], y ^ 2 + (b : ℤ_[p]) * y + (c : ℤ_[p]) = 0 ∧
      (p : ℤ_[p]) ^ 2 ∣ y - (a : ℤ_[p]) := by
  apply liftMonicQuadraticAtSquare (a : ℤ_[p]) (b : ℤ_[p]) (c : ℤ_[p])
  · simpa only [Int.cast_add, Int.cast_pow, Int.cast_mul] using (PadicInt.pow_p_dvd_int_iff 2 _).mpr ha
  · intro h
    apply hd
    apply (PadicInt.norm_int_lt_one_iff_dvd _).mp
    have hn := (PadicInt.norm_lt_one_iff_dvd _).mpr h
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using hn

theorem heightRootTwo [Fact (2 : ℕ).Prime] :
    ∃ t : ℤ_[2], t ^ 2 - t + 2 = 0 ∧ (2 : ℤ_[2]) ^ 2 ∣ t - 2 := by
  simpa [sub_eq_add_neg] using liftIntegralQuadraticAtSquare (p := 2) 2 (-1) 2 (by decide) (by decide)

theorem heightRootThree [Fact (3 : ℕ).Prime] :
    ∃ t : ℤ_[3], t ^ 2 + 2 = 0 ∧ (3 : ℤ_[3]) ^ 2 ∣ t - 4 := by
  simpa using liftIntegralQuadraticAtSquare (p := 3) 4 0 2 (by decide) (by decide)

theorem heightRootFive [Fact (5 : ℕ).Prime] :
    ∃ t : ℤ_[5], t ^ 2 + 1 = 0 ∧ (5 : ℤ_[5]) ^ 2 ∣ t - 7 := by
  simpa using liftIntegralQuadraticAtSquare (p := 5) 7 0 1 (by decide) (by decide)

#print axioms heightRootTwo
#print axioms heightRootThree
#print axioms heightRootFive

end K124.UnitaryNeighbors
