import ActualEtaFourierTable
import GaussianEtaBasisForms
import GaussianC4Fourier
import GaussianC8Fourier
import GaussianJplusFourier

namespace K124

open UpperHalfPlane
open scoped BigOperators Matrix ModularForm

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private def divisorsEight : Fin 4 → ℕ := ![1, 2, 4, 8]
private def divisorsSixteen : Fin 5 → ℕ := ![1, 2, 4, 8, 16]

private theorem divisorsEightCast :
    gaussianEightEtaDivisors = fun i => (divisorsEight i : ℤ) :=
  funext (by decide : ∀ i, gaussianEightEtaDivisors i = (divisorsEight i : ℤ))

private theorem divisorsSixteenCast :
    gaussianSixteenEtaDivisors = fun i => (divisorsSixteen i : ℤ) :=
  funext (by decide : ∀ i, gaussianSixteenEtaDivisors i = (divisorsSixteen i : ℤ))

theorem gaussianC4EtaFourierRows :
    ∀ n ≤ 3 * 122, ∀ j,
      (qExpansion 1 ((gaussianC4EtaForm j).val)).coeff n = (GaussianC4Fourier.basis n j : ℂ) := by
  refine actualEtaFourierRowsOfCheckedProducts (fun j => (gaussianC4EtaForm j).val) (by decide)
    GaussianC4Fourier.basis divisorsEight
    ![484, 0, 4, 0] ![0, 238, 0, 0] ![0, 2, 0, 4] ![4, 0, 2, 0]
    gaussianC4EtaExponents (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    change dilatedEtaProduct gaussianEightEtaDivisors (gaussianC4EtaExponents j.val) = _
    rw [divisorsEightCast]
  · intro j
    norm_num [divisorsEight, gaussianC4EtaExponents, Fin.sum_univ_succ] <;> ring
  · intro i
    fin_cases i <;> norm_num [gaussianC4EtaExponents]
  · intro j i
    fin_cases i <;> norm_num [gaussianC4EtaExponents, Nat.cast_succ] <;> ring
  · native_decide
  · native_decide

#print axioms gaussianC4EtaFourierRows

theorem gaussianC8EtaFourierRows :
    ∀ n ≤ 3 * 123, ∀ j,
      (qExpansion 1 ((gaussianC8EtaForm j).val)).coeff n = (GaussianC8Fourier.basis n j : ℂ) := by
  refine actualEtaFourierRowsOfCheckedProducts (fun j => (gaussianC8EtaForm j).val) (by decide)
    GaussianC8Fourier.basis divisorsEight
    ![490, 0, 1, 2] ![0, 243, 0, 0] ![0, 2, 0, 4] ![4, 0, 2, 0]
    gaussianC8EtaExponents (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    change dilatedEtaProduct gaussianEightEtaDivisors (gaussianC8EtaExponents j.val) = _
    rw [divisorsEightCast]
  · intro j
    norm_num [divisorsEight, gaussianC8EtaExponents, Fin.sum_univ_succ] <;> ring
  · intro i
    fin_cases i <;> norm_num [gaussianC8EtaExponents]
  · intro j i
    fin_cases i <;> norm_num [gaussianC8EtaExponents, Nat.cast_succ] <;> ring
  · native_decide
  · native_decide

#print axioms gaussianC8EtaFourierRows

theorem gaussianJplusEtaFourierRows :
    ∀ n ≤ 3 * 121, ∀ j,
      (qExpansion 1 ((gaussianJplusEtaForm j).val)).coeff n = (GaussianJplusFourier.basis n j : ℂ) := by
  refine actualEtaFourierRowsOfCheckedProducts (fun j => (gaussianJplusEtaForm j).val) (by decide)
    GaussianJplusFourier.basis divisorsSixteen
    ![240, 0, 6, 0, 0] ![0, 120, 0, 0, 0] ![0, 1, 0, 0, 2] ![2, 0, 0, 1, 0]
    gaussianJplusEtaExponents (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    change dilatedEtaProduct gaussianSixteenEtaDivisors (gaussianJplusEtaExponents j.val) = _
    rw [divisorsSixteenCast]
  · intro j
    norm_num [divisorsSixteen, gaussianJplusEtaExponents, Fin.sum_univ_succ] <;> ring
  · intro i
    fin_cases i <;> norm_num [gaussianJplusEtaExponents]
  · intro j i
    fin_cases i <;> norm_num [gaussianJplusEtaExponents, Nat.cast_succ] <;> ring
  · native_decide
  · native_decide

#print axioms gaussianJplusEtaFourierRows

end K124
