import LevelThreeEtaExpansion
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace K124

open Filter Function Polynomial
open scoped Topology Polynomial

noncomputable section

/-- Polynomial approximations of the Euler product at q to the indicated power. -/
def etaEulerPartialPolynomial (a m : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range m, (1 - X ^ (a * (i + 1)))

theorem etaEulerPartialCoefficientStable {a : ℕ} (ha : 0 < a) (n : ℕ) {m : ℕ}
    (hm : n ≤ m) : (etaEulerPartialPolynomial a m).coeff n = (etaEulerPartialPolynomial a n).coeff n := by
  induction m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hm; rfl
  | succ m ih =>
    by_cases he : n = m + 1
    · rw [he]
    have hnm : n ≤ m := by omega
    have hlt : n < a * (m + 1) := by
      have hmul := Nat.mul_le_mul_right (m + 1) (show 1 ≤ a from ha)
      simp only [one_mul] at hmul
      omega
    rw [etaEulerPartialPolynomial, Finset.prod_range_succ, ← etaEulerPartialPolynomial,
      mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow', if_neg hlt.not_ge,
      sub_zero, ih hnm]

private theorem etaEulerPartialLocallyUniform {a : ℕ} (ha : 0 < a) :
    TendstoLocallyUniformlyOn (fun m q => (etaEulerPartialPolynomial a m).eval q)
      (fun q : ℂ => etaEulerBody (q ^ a)) atTop (Metric.ball 0 1) := by
  have hmap : Set.MapsTo (fun q : ℂ => q ^ a) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro q hq
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) ha.ne'
  have h := (ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.comp
    (fun q : ℂ => q ^ a) hmap (by fun_prop)).tendstoLocallyUniformlyOn_finsetRange
  apply h.congr
  intro m q _
  simp [etaEulerPartialPolynomial, Polynomial.eval_prod, ← pow_mul]

private theorem iteratedDerivPolynomialEval (p : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun x => p.eval x) = fun x => (Polynomial.derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', show deriv (fun x => p.eval x) = fun x => p.derivative.eval x from funext fun _ => p.deriv,
      ih, Function.iterate_succ_apply]

private theorem etaEulerPartialIteratedDerivLocallyUniform {a : ℕ} (ha : 0 < a) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun m => iteratedDeriv n (fun q => (etaEulerPartialPolynomial a m).eval q))
      (iteratedDeriv n (fun q : ℂ => etaEulerBody (q ^ a))) atTop (Metric.ball 0 1) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using etaEulerPartialLocallyUniform ha
  | succ n ih =>
    have hDiff (m : ℕ) : DifferentiableOn ℂ (iteratedDeriv n (fun q =>
        (etaEulerPartialPolynomial a m).eval q)) (Metric.ball 0 1) := by
      rw [iteratedDerivPolynomialEval]
      exact fun _ _ => Polynomial.differentiableWithinAt _
    simpa only [iteratedDeriv_succ, Function.comp_def] using
      ih.deriv (Eventually.of_forall hDiff) Metric.isOpen_ball

/-- The nth Taylor coefficient of the infinite Euler product agrees with
the finite product through n factors. This uses locally uniform convergence
of the derivatives and stabilization of the polynomial coefficient. -/
theorem etaEulerBodyTaylorOfFiniteProduct {a : ℕ} (ha : 0 < a) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q : ℂ => etaEulerBody (q ^ a)) 0 =
      (etaEulerPartialPolynomial a n).coeff n := by
  have hStable : (fun m => iteratedDeriv n (fun q => (etaEulerPartialPolynomial a m).eval q) 0)
      =ᶠ[atTop] fun _ => (n.factorial : ℂ) * (etaEulerPartialPolynomial a n).coeff n := by
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [iteratedDerivPolynomialEval]
    change (Polynomial.derivative^[n] (etaEulerPartialPolynomial a m)).eval 0 = _
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, nsmul_eq_mul, etaEulerPartialCoefficientStable ha n hm]
  have hLim := (etaEulerPartialIteratedDerivLocallyUniform ha n).tendsto_at (a := (0 : ℂ)) (by simp)
  have hEq := tendsto_nhds_unique hLim (tendsto_const_nhds.congr' hStable.symm)
  rw [hEq, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

#print axioms etaEulerBodyTaylorOfFiniteProduct

end

end K124
