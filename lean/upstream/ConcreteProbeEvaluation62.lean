import HeckeEvaluationCoordinates
import EisensteinProbeObstructions
import GaussianTraceWithPrimeUnits62

/-! Evaluation-based constructors for the existing degree-124 unitary spectra. -/

namespace K124

open HeckeEvaluationCoordinates
open scoped Matrix

noncomputable section

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- On the Gaussian full space, the two evaluation identities send a nonzero
unitary Hecke eigenvector to the pencil used by the Gaussian probe. -/
theorem gaussianUnitarySpectralTraceOfEvaluation62
    (ev : W →ₗ[F] (GaussianPair.I → F)) (T : W →ₗ[F] W) (b : GaussianPair.I → W)
    (hdim : Module.finrank F W ≤ Fintype.card GaussianPair.I)
    (hEvalUnit : IsUnit (evaluationMatrix ev b).det)
    (hEval : GaussianPair.evaluation.map (Int.castRingHom F) = evaluationMatrix ev b)
    (hAction : GaussianPair.action.map (Int.castRingHom F) = evaluationMatrix (ev.comp T) b)
    {w : W} (hw : w ≠ 0) {z a t : F}
    (hEig : T w = ((3 : F) ^ 122 * a) • w)
    (ha : a = (3 : F) ^ 2 * (z + z⁻¹) + (3 - 1)) (ht : t = z + 1 + z⁻¹) :
    GaussianSpectralTrace F GaussianPair.evaluation GaussianPair.action t := by
  obtain ⟨v, hv, hPencil⟩ := pencilEigenvectorOfEvaluation (Int.castRingHom F)
    ev T b hdim hEvalUnit GaussianPair.evaluation GaussianPair.action hEval hAction hw hEig
  exact .unitary z a v hv hPencil ha ht

section Eisenstein

open EisensteinRecovery

variable [CharZero F]

private theorem eisensteinEvaluationUnit
    (ev : W →ₗ[F] (I → F)) (b : I → W)
    (hEval : evaluation.map (Int.castRingHom F) = evaluationMatrix ev b) :
    IsUnit (evaluationMatrix ev b).det := by
  rw [← hEval]
  change IsUnit (evaluation.map (fun z : ℤ => (z : F))).det
  rw [← Int.cast_det]
  exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr evaluationDeterminantNonzero)

/-- The checked Eisenstein evaluation determinant gives the coordinates
needed by the unitary alternative at either Eisenstein probe. -/
theorem eisensteinUnitarySpectralTraceOfEvaluation62 (q : ℕ) {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℤ} {A : Matrix (Fin m) (Fin m) ℤ} {B : Matrix I I ℤ}
    (ev : W →ₗ[F] (I → F)) (T : W →ₗ[F] W) (b : I → W)
    (hdim : Module.finrank F W ≤ Fintype.card I)
    (hEval : evaluation.map (Int.castRingHom F) = evaluationMatrix ev b)
    (hAction : B.map (Int.castRingHom F) = evaluationMatrix (ev.comp T) b)
    {w : W} (hw : w ≠ 0) {z a t : F}
    (hEig : T w = ((q : F) ^ 122 * a) • w)
    (ha : a = (q : F) ^ 2 * (z + z⁻¹) + ((q : F) - 1)) (ht : t = z + 1 + z⁻¹) :
    EisensteinSpectralTrace F q C A B t := by
  obtain ⟨v, hv, hPencil⟩ := pencilEigenvectorOfEvaluation (Int.castRingHom F)
    ev T b hdim (eisensteinEvaluationUnit ev b hEval) evaluation B hEval hAction hw hEig
  exact .unitary a z v hv hPencil ha ht

/-- The denominator-cleared recovery identity controls the actual operator
on the whole Eisenstein space once the two evaluation matrices are identified. -/
theorem eisensteinRecoveredActionOfEvaluation62
    (ev : W →ₗ[F] (I → F)) (T : W →ₗ[F] W) (b : I → W)
    (hdim : Module.finrank F W ≤ Fintype.card I)
    (B R : Matrix I I ℤ)
    (hEval : evaluation.map (Int.castRingHom F) = evaluationMatrix ev b)
    (hAction : B.map (Int.castRingHom F) = evaluationMatrix (ev.comp T) b)
    (hRecovery : evaluation * R = (2 : ℤ) • B) (c : I → F) :
    synthesis b ((R.map (Int.castRingHom F)).mulVec c) = (2 : F) • T (synthesis b c) := by
  let φ := Int.castRingHom F
  have hTwo : ((2 : ℤ) • B).map φ = (2 : F) • B.map φ := by
    ext i j
    change φ ((2 : ℤ) * B i j) = (2 : F) * φ (B i j)
    rw [map_mul]
    rw [show φ (2 : ℤ) = (2 : F) from by simp [φ]]
  have hMap := congrArg (fun M : Matrix I I ℤ => M.map φ) hRecovery
  rw [Matrix.map_mul, hTwo, hEval, hAction] at hMap
  exact scaled_operator_eq_of_matrix_identity ev T b hdim
    (eisensteinEvaluationUnit ev b hEval) (R.map φ) 2 hMap c

end Eisenstein

#print axioms gaussianUnitarySpectralTraceOfEvaluation62
#print axioms eisensteinUnitarySpectralTraceOfEvaluation62
#print axioms eisensteinRecoveredActionOfEvaluation62

end

end K124
