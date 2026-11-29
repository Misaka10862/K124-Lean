import UnitaryStoredHeckeActionMatrix
import EisensteinProbeObstructions
import GaussianSelmerComparison
import SpectralScalarTransport

/-! Convert actual negative Hecke eigenvectors to the rank-three trace witnesses. -/

namespace K124.UnitaryNeighbors

open NumberField InfinitePlace UnitaryPolynomial QuadraticNeighborRowCertificate Matrix
open HeckeEvaluationCoordinates
open UpperTheory.V

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private theorem pencilOfCoordinates {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ev : V →ₗ[ℂ] (Fin d → ℂ)) (T : V →ₗ[ℂ] V) (b : Fin d → V)
    (coords : (Fin d → ℂ) ≃ₗ[ℂ] V) (hb : ∀ c, coords c = synthesis b c)
    (E B : Matrix (Fin d) (Fin d) ℤ)
    (hEval : E.map (Int.castRingHom ℂ) = evaluationMatrix ev b)
    (hAction : B.map (Int.castRingHom ℂ) = evaluationMatrix (ev.comp T) b)
    {f : V} (hf : f ≠ 0) {a : ℂ} (he : T f = a • f) :
    ∃ c : Fin d → ℂ, c ≠ 0 ∧
      (B.map (Int.castRingHom ℂ)).mulVec c = a • (E.map (Int.castRingHom ℂ)).mulVec c := by
  let c := coords.symm f
  have hSyn : synthesis b c = f := (hb c).symm.trans (coords.apply_symm_apply f)
  refine ⟨c, ?_, ?_⟩
  · intro h
    rw [← hSyn, h, map_zero] at hf
    exact hf rfl
  · rw [hAction, ← eval_operator_synthesis, hSyn, he, map_smul, ← hSyn, eval_synthesis, hEval]

namespace Probe2

open EisensteinStoredEvaluation

theorem spectralTrace62_of_negativeEigenvector (w : {v : InfinitePlace (Kstar 3) // IsComplex v})
    (hRows : ∀ i c, readZero (storedQuadraticRow setup table i) c.val = 2 * EisensteinRecovery.action2 i c)
    {f : Space w} (hf : f ≠ 0) {a z t : ℂ} (hEigen : heckeNegative62 w.val f = a • f)
    (ha : a = (2 : ℂ)^2 * (z + z⁻¹) + (2 - 1)) (ht : t = z + 1 + z⁻¹) :
    EisensteinSpectralTraceAtTwo ℂ t := by
  let H : Space w →ₗ[ℂ] Space w := heckeNegative62 w.val
  let s : ℂ := (2 : ℂ)^122
  have hScaled : (s • H) f = (s * a) • f := by
    change s • H f = (s * a) • f
    rw [show H f = a • f from hEigen, smul_smul]
  obtain ⟨v, hv, hPencil⟩ := pencilOfCoordinates (V := Space w) (evaluate w) (s • H)
    (seed w) (coordinates w)
    (fun c => by simp only [EisensteinStoredEvaluation.coordinates, synthesisEquiv, LinearEquiv.ofBijective_apply])
    EisensteinRecovery.evaluation EisensteinRecovery.action2 (matrix_eq w) (actionMatrix62_of_rows w hRows)
    (f := f) hf (a := s * a) hScaled
  exact .unitary a z v hv hPencil ha ht

end Probe2

namespace Probe3

open GaussianStoredEvaluation

theorem spectralTrace62_of_negativeEigenvector (w : {v : InfinitePlace GaussianField // IsComplex v})
    (hRows : ∀ i c, readZero (storedQuadraticRow setup table i) c.val = 2 * GaussianPair.action i c)
    {f : Space w} (hf : f ≠ 0) {a z t : ℂ} (hEigen : heckeNegative62 w.val f = a • f)
    (ha : a = (3 : ℂ)^2 * (z + z⁻¹) + (3 - 1)) (ht : t = z + 1 + z⁻¹) :
    GaussianSpectralTrace ℂ GaussianPair.evaluation GaussianPair.action t := by
  let H : Space w →ₗ[ℂ] Space w := heckeNegative62 w.val
  let s : ℂ := (3 : ℂ)^122
  have hScaled : (s • H) f = (s * a) • f := by
    change s • H f = (s * a) • f
    rw [show H f = a • f from hEigen, smul_smul]
  obtain ⟨v, hv, hPencil⟩ := pencilOfCoordinates (V := Space w) (evaluate w) (s • H)
    (seed w) (coordinates w)
    (fun c => by simp only [GaussianStoredEvaluation.coordinates, synthesisEquiv, LinearEquiv.ofBijective_apply])
    GaussianPair.evaluation GaussianPair.action (matrix_eq w) (actionMatrix62_of_rows w hRows)
    (f := f) hf (a := s * a) hScaled
  exact .unitary z a v hv hPencil ha ht

end Probe3

namespace Probe5

open EisensteinStoredEvaluation

theorem spectralTrace62_of_negativeEigenvector (w : {v : InfinitePlace (Kstar 3) // IsComplex v})
    (hRows : ∀ i c, readZero (storedQuadraticRow setup table i) c.val = 2 * EisensteinRecovery.action5 i c)
    {f : Space w} (hf : f ≠ 0) {a z t : ℂ} (hEigen : heckeNegative62 w.val f = a • f)
    (ha : a = (5 : ℂ)^2 * (z + z⁻¹) + (5 - 1)) (ht : t = z + 1 + z⁻¹) :
    EisensteinSpectralTraceAtFive ℂ t := by
  let H : Space w →ₗ[ℂ] Space w := heckeNegative62 w.val
  let s : ℂ := (5 : ℂ)^122
  have hScaled : (s • H) f = (s * a) • f := by
    change s • H f = (s * a) • f
    rw [show H f = a • f from hEigen, smul_smul]
  obtain ⟨v, hv, hPencil⟩ := pencilOfCoordinates (V := Space w) (evaluate w) (s • H)
    (seed w) (coordinates w)
    (fun c => by simp only [EisensteinStoredEvaluation.coordinates, synthesisEquiv, LinearEquiv.ofBijective_apply])
    EisensteinRecovery.evaluation EisensteinRecovery.action5 (matrix_eq w) (actionMatrix62_of_rows w hRows)
    (f := f) hf (a := s * a) hScaled
  exact .unitary a z v hv hPencil ha ht

end Probe5

theorem mapEisensteinSpectralTrace {F L : Type*} [Field F] [Field L] (e : F ≃+* L)
    {q n m : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {A : Matrix (Fin m) (Fin m) ℤ}
    {B : Matrix EisensteinRecovery.I EisensteinRecovery.I ℤ} {t : F}
    (h : EisensteinSpectralTrace F q C A B t) : EisensteinSpectralTrace L q C A B (e t) := by
  have eTwo : e (2 : F) = (2 : L) := map_ofNat e 2
  rcases h with ⟨a, v, hv, he, ht⟩ | ⟨a, v, hv, he, ht⟩ | ⟨a, z, v, hv, he, ha, ht⟩
  · obtain ⟨w, hw, hw'⟩ := heckeEigenvectorUnderRingEquiv e C a v hv he
    exact .typeII (e a) w hw hw' (by simpa [eTwo] using congrArg e ht)
  · obtain ⟨w, hw, hw'⟩ := heckeEigenvectorUnderRingEquiv e A a v hv he
    exact .adjoint (e a) w hw hw' (by simpa [eTwo] using congrArg e ht)
  · obtain ⟨w, hw, hw'⟩ := pencilEigenvectorUnderRingEquiv e B EisensteinRecovery.evaluation _ v hv he
    exact .unitary (e a) (e z) w hw (by simpa using hw')
      (by simpa using congrArg e ha) (by simpa using congrArg e ht)

theorem mapGaussianSpectralTrace {F L : Type*} [Field F] [Field L] (e : F ≃+* L)
    {n : ℕ} {E B : Matrix (Fin n) (Fin n) ℤ} {t : F}
    (h : GaussianSpectralTrace F E B t) : GaussianSpectralTrace L E B (e t) := by
  have eTwo : e (2 : F) = (2 : L) := map_ofNat e 2
  have eThree : e (3 : F) = (3 : L) := map_ofNat e 3
  rcases h with ⟨a, v, hv, he, ht⟩ | ⟨a, v, hv, he, ht⟩ | ⟨a, v, hv, he, ht⟩ |
      ⟨z, a, v, hv, he, ha, ht⟩
  · obtain ⟨w, hw, hw'⟩ := heckeEigenvectorUnderRingEquiv e _ a v hv he
    exact .typeIIFour (e a) w hw hw' (by simpa [eTwo, eThree] using congrArg e ht)
  · obtain ⟨w, hw, hw'⟩ := heckeEigenvectorUnderRingEquiv e _ a v hv he
    exact .typeIIEight (e a) w hw hw' (by simpa [eTwo, eThree] using congrArg e ht)
  · obtain ⟨w, hw, hw'⟩ := heckeEigenvectorUnderRingEquiv e _ a v hv he
    exact .adjoint (e a) w hw hw' (by simpa [eTwo, eThree] using congrArg e ht)
  · obtain ⟨w, hw, hw'⟩ := pencilEigenvectorUnderRingEquiv e B E _ v hv he
    exact .unitary (e z) (e a) w hw (by simpa [eThree] using hw')
      (by simpa [eThree] using congrArg e ha) (by simpa using congrArg e ht)

#print axioms Probe2.spectralTrace62_of_negativeEigenvector
#print axioms Probe3.spectralTrace62_of_negativeEigenvector
#print axioms Probe5.spectralTrace62_of_negativeEigenvector
#print axioms mapEisensteinSpectralTrace
#print axioms mapGaussianSpectralTrace

end

end K124.UnitaryNeighbors
