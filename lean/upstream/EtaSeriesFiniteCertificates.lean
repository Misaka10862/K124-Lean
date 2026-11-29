import EtaQuotientCoefficientIdentities
import TruncatedSeriesCertificates

namespace K124

open UpperHalfPlane Polynomial
open scoped Polynomial ModularForm

def etaEulerPartialArray (N a : ℕ) : ℕ → Array ℤ
  | 0 => seriesOne N
  | m + 1 =>
    let prev := etaEulerPartialArray N a m
    let e := a * (m + 1)
    Array.ofFn fun n : Fin (N + 1) =>
      seriesEntry prev n.val - if e ≤ n.val then seriesEntry prev (n.val - e) else 0

private theorem etaEulerPartialArrayCorrect (N a m n : ℕ) (hn : n ≤ N) :
    (seriesEntry (etaEulerPartialArray N a m) n : ℂ) = (etaEulerPartialPolynomial a m).coeff n := by
  induction m generalizing n with
  | zero =>
    rw [etaEulerPartialArray, seriesOne, seriesEntryOfFn _ _ (Nat.lt_succ_of_le hn)]
    by_cases h : n = 0 <;> simp [etaEulerPartialPolynomial, h, Polynomial.coeff_one]
  | succ m ih =>
    rw [etaEulerPartialArray, seriesEntryOfFn _ _ (Nat.lt_succ_of_le hn)]
    change ((seriesEntry (etaEulerPartialArray N a m) n -
      if a * (m + 1) ≤ n then seriesEntry (etaEulerPartialArray N a m) (n - a * (m + 1)) else 0 : ℤ) : ℂ) = _
    rw [etaEulerPartialPolynomial, Finset.prod_range_succ, ← etaEulerPartialPolynomial,
      mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
    push_cast
    by_cases h : a * (m + 1) ≤ n
    · rw [if_pos h, if_pos h, ih n hn, ih _ ((Nat.sub_le _ _).trans hn)]
    · rw [if_neg h, if_neg h, ih n hn]

theorem etaEulerArrayRepresents (N a : ℕ) (ha : 0 < a) :
    RepresentsSeries N (etaEulerPartialArray N a N) (etaEulerTaylor a) := by
  intro n hn
  rw [etaEulerPartialArrayCorrect _ _ _ _ hn, etaEulerPartialCoefficientStable ha n hn, etaEulerTaylorCoeff a ha]

private theorem etaEulerConstant (a : ℕ) (ha : 0 < a) : (etaEulerTaylor a).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, etaEulerTaylorCoeff a ha]
  simp [etaEulerPartialPolynomial]

private theorem etaEulerCubeConstantNe (a : ℕ) (ha : 0 < a) : (etaEulerTaylor a ^ 3).coeff 0 ≠ 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, etaEulerConstant a ha, one_pow]
  exact one_ne_zero

noncomputable def arrayFormalSeries (a : Array ℤ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (seriesEntry a n : ℂ)

theorem arrayFormalSeriesRepresents (N : ℕ) (a : Array ℤ) : RepresentsSeries N a (arrayFormalSeries a) := by
  intro n _
  rw [arrayFormalSeries, PowerSeries.coeff_mk]

def etaSeriesDenominator (N a : ℕ) : Array ℤ := seriesPower N (etaEulerPartialArray N a N) 3

def etaSeriesNumerator (N a : ℕ) : Array ℤ := seriesPower N (etaEulerPartialArray N a N) 9

theorem eta0ArrayRepresents (N : ℕ) (a : Array ℤ)
    (h : ∀ n : Fin (N + 1), seriesEntry (seriesProduct N a (etaSeriesDenominator N 3)) n.val =
      seriesEntry (etaSeriesNumerator N 1) n.val) :
    RepresentsSeries N a (qExpansion 1 levelThreeEta0Modular) := by
  have hL := seriesProductRepresents (arrayFormalSeriesRepresents N a)
    (seriesPowerRepresents (etaEulerArrayRepresents N 3 (by decide)) 3)
  have hR := seriesPowerRepresents (etaEulerArrayRepresents N 1 (by decide)) 9
  intro n hn
  rw [arrayFormalSeriesRepresents N a n hn]
  refine powerSeriesCoefficientsCancelUnit (etaEulerCubeConstantNe 3 (by decide)) ?_ n hn
  intro j hj
  rw [levelThreeEta0CoefficientIdentity]
  rw [← hL j hj, ← hR j hj]
  exact congrArg (fun x : ℤ => (x : ℂ)) (h ⟨j, Nat.lt_succ_of_le hj⟩)

theorem eta1ArrayRepresents (N : ℕ) (a : Array ℤ)
    (h : ∀ n : Fin (N + 1), seriesEntry (seriesProduct N a (etaSeriesDenominator N 1)) n.val =
      seriesEntry (seriesProduct N (seriesX N) (etaSeriesNumerator N 3)) n.val) :
    RepresentsSeries N a (qExpansion 1 levelThreeEta1Modular) := by
  have hL := seriesProductRepresents (arrayFormalSeriesRepresents N a)
    (seriesPowerRepresents (etaEulerArrayRepresents N 1 (by decide)) 3)
  have hR := seriesProductRepresents (seriesXRepresents N) (seriesPowerRepresents
    (etaEulerArrayRepresents N 3 (by decide)) 9)
  intro n hn
  rw [arrayFormalSeriesRepresents N a n hn]
  refine powerSeriesCoefficientsCancelUnit (etaEulerCubeConstantNe 1 (by decide)) ?_ n hn
  intro j hj
  rw [levelThreeEta1CoefficientIdentity]
  rw [← hL j hj, ← hR j hj]
  exact congrArg (fun x : ℤ => (x : ℂ)) (h ⟨j, Nat.lt_succ_of_le hj⟩)

#print axioms etaEulerArrayRepresents
#print axioms eta0ArrayRepresents
#print axioms eta1ArrayRepresents

end K124
