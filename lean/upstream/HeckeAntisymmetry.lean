import Mathlib.Algebra.Module.LinearMap.Basic

namespace K124

/-- Subtracting the conjugate from a Hecke eigenvector puts it in the
negative space and preserves its eigenvalue. -/
theorem negativeHeckeEigenvector {F V : Type*} [Semiring F] [AddCommGroup V] [Module F V]
    (J T : V →ₗ[F] V)
    (hInvolution : ∀ x, J (J x) = x)
    (hComm : ∀ x, T (J x) = J (T x))
    (x : V) (c : F) (hDistinct : x ≠ J x) (hEig : T x = c • x) :
    ∃ y, y ≠ 0 ∧ J y = -y ∧ T y = c • y := by
  refine ⟨x - J x, sub_ne_zero.mpr hDistinct, ?_, ?_⟩
  · rw [map_sub, hInvolution, neg_sub]
  · rw [map_sub, hComm, hEig, map_smul, smul_sub]

#print axioms negativeHeckeEigenvector

end K124
