import RankThreeRamifiedLatticeBasis

/-! Integral Witt bases for the inert quadratic probes via explicit
norm and trace equations. -/

namespace K124.UnitaryNeighbors

open Matrix Polynomial Formalism.UG
open scoped Matrix

noncomputable section

variable {R : Type} [CommRing R] (σ : R →+* R)

/-- A norm-minus-one scalar gives the first isotropic vector. A trace-one
scalar then supplies an integral isotropic partner. -/
theorem integralWittBasisOfNormTrace (hσσ : ∀ t, σ (σ t) = t) (u c : R)
    (hu : σ u * u = -1) (hc : σ c + c = 1) :
    ∃ T : GL (Fin 3) R, cT σ T.val * T.val = -antiHermitianGram3 R := by
  let x : Fin 3 → R := ![1, u, 0]
  let y : Fin 3 → R := ![1 - c, -(c * u), 0]
  refine integralBasisOfHyperbolicPair3 σ hσσ x y ?_ ?_ ?_
  · change (∑ i, σ (x i) * x i) = 0
    simp [x, Fin.sum_univ_three, hu]
  · change (∑ i, σ (y i) * y i) = 0
    simp [y, Fin.sum_univ_three]
    linear_combination σ c * c * hu - hc
  · change (∑ i, σ (x i) * y i) = 1
    simp [x, y, Fin.sum_univ_three]
    linear_combination -c * hu

private theorem exists_padicIntTwoNormRoot [Fact (2 : ℕ).Prime] :
    ∃ a : ℤ_[2], a ^ 2 - a + 2 = 0 := by
  let f : Polynomial ℤ := X ^ 2 - X + C 2
  have hEval : f.aeval (0 : ℤ_[2]) = 2 := by simp [f, map_ofNat]
  have hDeriv : f.derivative.aeval (0 : ℤ_[2]) = -1 := by simp [f, pow_two, derivative_mul]
  have hv : ‖f.aeval (0 : ℤ_[2])‖ < ‖f.derivative.aeval (0 : ℤ_[2])‖ ^ 2 := by
    rw [hEval, hDeriv, norm_neg, norm_one, one_pow]
    exact (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_refl _)
  obtain ⟨t, ht, _⟩ := hensels_lemma hv
  exact ⟨t, by simpa [f, map_ofNat] using ht⟩

private theorem exists_padicIntFiveNormRoot [Fact (5 : ℕ).Prime] :
    ∃ a : ℤ_[5], a ^ 2 - 2 * a + 5 = 0 := by
  let f : Polynomial ℤ := X ^ 2 - C 2 * X + C 5
  have hEval : f.aeval (0 : ℤ_[5]) = 5 := by simp [f, map_ofNat]
  have hDeriv : f.derivative.aeval (0 : ℤ_[5]) = -2 := by simp [f, pow_two, derivative_mul, map_ofNat]
  have ht : ‖(2 : ℤ_[5])‖ = 1 := le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => by
    have h' : ‖((2 : ℤ) : ℤ_[5])‖ < 1 := by exact_mod_cast h
    exact (by decide : ¬ (5 : ℤ) ∣ 2) ((PadicInt.norm_int_lt_one_iff_dvd _).1 h'))
  have hv : ‖f.aeval (0 : ℤ_[5])‖ < ‖f.derivative.aeval (0 : ℤ_[5])‖ ^ 2 := by
    rw [hEval, hDeriv, norm_neg, ht, one_pow]
    exact (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_refl _)
  obtain ⟨t, h, _⟩ := hensels_lemma hv
  exact ⟨t, by simpa [f, map_ofNat] using h⟩

private theorem integralWittBasisOfEisensteinRoot (hσσ : ∀ t, σ (σ t) = t)
    (z a b : R) (hz : z ^ 2 + z + 1 = 0) (hσz : σ z = -1 - z)
    (hσa : σ a = a) (hσb : σ b = b) (ha : a ^ 2 - b * a + b ^ 2 + 1 = 0) :
    ∃ T : GL (Fin 3) R, cT σ T.val * T.val = -antiHermitianGram3 R := by
  apply integralWittBasisOfNormTrace σ hσσ (a + b * z) (-z)
  · simp only [map_add, map_mul, hσa, hσb, hσz]
    linear_combination ha - b ^ 2 * hz
  · rw [map_neg, hσz]
    ring

theorem eisensteinInertWittBasisTwo [Fact (2 : ℕ).Prime] (hσσ : ∀ t, σ (σ t) = t)
    (j : ℤ_[2] →+* R) (hj : ∀ t, σ (j t) = j t)
    (z : R) (hz : z ^ 2 + z + 1 = 0) (hσz : σ z = -1 - z) :
    ∃ T : GL (Fin 3) R, cT σ T.val * T.val = -antiHermitianGram3 R := by
  obtain ⟨a, ha⟩ := exists_padicIntTwoNormRoot
  apply integralWittBasisOfEisensteinRoot σ hσσ z (j a) 1 hz hσz (hj a) (map_one σ)
  have h : (j a) ^ 2 - j a + 2 = 0 := by simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using congrArg j ha
  linear_combination h

theorem eisensteinInertWittBasisFive [Fact (5 : ℕ).Prime] (hσσ : ∀ t, σ (σ t) = t)
    (j : ℤ_[5] →+* R) (hj : ∀ t, σ (j t) = j t)
    (z : R) (hz : z ^ 2 + z + 1 = 0) (hσz : σ z = -1 - z) :
    ∃ T : GL (Fin 3) R, cT σ T.val * T.val = -antiHermitianGram3 R := by
  obtain ⟨a, ha⟩ := exists_padicIntFiveNormRoot
  apply integralWittBasisOfEisensteinRoot σ hσσ z (j a) 2 hz hσz (hj a) (map_ofNat σ 2)
  have h : (j a) ^ 2 - 2 * j a + 5 = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] using congrArg j ha
  linear_combination h

#print axioms integralWittBasisOfNormTrace
#print axioms eisensteinInertWittBasisTwo
#print axioms eisensteinInertWittBasisFive

end

end K124.UnitaryNeighbors
