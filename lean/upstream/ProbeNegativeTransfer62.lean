import ConcreteProbeEvaluation62
import HeckeNegativeSubspace

/-! Transfer from separated conjugate eigenvectors to the existing probe spectra. -/

namespace K124

open HeckeEvaluationCoordinates

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The separating Hecke operator supplies a nonzero negative vector for the
actual Gaussian pencil once the negative-space evaluation maps are identified. -/
theorem gaussianUnitarySpectralTraceOfSeparator62
    (J T S : V →ₗ[F] V) (hJ : ∀ v, J (J v) = v) (hComm : ∀ v, T (J v) = J (T v))
    [FiniteDimensional F (negativeHeckeSpace J)]
    (ev : negativeHeckeSpace J →ₗ[F] (GaussianPair.I → F)) (b : GaussianPair.I → negativeHeckeSpace J)
    (hdim : Module.finrank F (negativeHeckeSpace J) ≤ Fintype.card GaussianPair.I)
    (hEvalUnit : IsUnit (evaluationMatrix ev b).det)
    (hEval : GaussianPair.evaluation.map (Int.castRingHom F) = evaluationMatrix ev b)
    (hAction : GaussianPair.action.map (Int.castRingHom F) =
      evaluationMatrix (ev.comp (restrictNegativeHecke J T hComm)) b)
    {v : V} (hv : v ≠ 0) {β γ z a t : F}
    (hEig : T v = ((3 : F) ^ 122 * a) • v)
    (hSv : S v = β • v) (hSJv : S (J v) = γ • J v) (hSep : β ≠ γ)
    (ha : a = (3 : F) ^ 2 * (z + z⁻¹) + (3 - 1)) (ht : t = z + 1 + z⁻¹) :
    GaussianSpectralTrace F GaussianPair.evaluation GaussianPair.action t := by
  obtain ⟨w, hw, hwEig⟩ := negativeHeckeEigenvectorOfSeparator J T S hJ hComm hv hEig hSv hSJv hSep
  exact gaussianUnitarySpectralTraceOfEvaluation62 ev (restrictNegativeHecke J T hComm)
    b hdim hEvalUnit hEval hAction hw hwEig ha ht

open EisensteinRecovery in
/-- An Eisenstein probe uses the same negative-space transfer and its checked
evaluation determinant. -/
theorem eisensteinUnitarySpectralTraceOfSeparator62 [CharZero F] (q : ℕ) {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℤ} {A : Matrix (Fin m) (Fin m) ℤ} {B : Matrix I I ℤ}
    (J T S : V →ₗ[F] V) (hJ : ∀ v, J (J v) = v) (hComm : ∀ v, T (J v) = J (T v))
    [FiniteDimensional F (negativeHeckeSpace J)]
    (ev : negativeHeckeSpace J →ₗ[F] (I → F)) (b : I → negativeHeckeSpace J)
    (hdim : Module.finrank F (negativeHeckeSpace J) ≤ Fintype.card I)
    (hEval : evaluation.map (Int.castRingHom F) = evaluationMatrix ev b)
    (hAction : B.map (Int.castRingHom F) =
      evaluationMatrix (ev.comp (restrictNegativeHecke J T hComm)) b)
    {v : V} (hv : v ≠ 0) {β γ z a t : F}
    (hEig : T v = ((q : F) ^ 122 * a) • v)
    (hSv : S v = β • v) (hSJv : S (J v) = γ • J v) (hSep : β ≠ γ)
    (ha : a = (q : F) ^ 2 * (z + z⁻¹) + ((q : F) - 1)) (ht : t = z + 1 + z⁻¹) :
    EisensteinSpectralTrace F q C A B t := by
  obtain ⟨w, hw, hwEig⟩ := negativeHeckeEigenvectorOfSeparator J T S hJ hComm hv hEig hSv hSJv hSep
  exact eisensteinUnitarySpectralTraceOfEvaluation62 q ev (restrictNegativeHecke J T hComm)
    b hdim hEval hAction hw hwEig ha ht

#print axioms gaussianUnitarySpectralTraceOfSeparator62
#print axioms eisensteinUnitarySpectralTraceOfSeparator62

end K124
