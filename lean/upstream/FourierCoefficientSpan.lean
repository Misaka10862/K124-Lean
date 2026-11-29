import FourierMatrix

namespace K124

/-- Initial-coefficient injectivity and a unimodular coefficient matrix
give the required Fourier span at all indices covered by the table. -/
theorem fourierSpanOfInitialCoefficientInjectivity
    {F M : Type*} [Field F] [AddCommGroup M] [Module F M] {d N : ℕ} (hBound : d ≤ N)
    (a : M →ₗ[F] (ℕ → F)) (f : M) (forms : Fin d → M) (basis : ℕ → Fin d → ℤ)
    (hInjective : Function.Injective fun g (i : Fin d) => a g (i.val + 1))
    (hRows : (firstFourierRows basis).det = 1)
    (hCoeff : ∀ n ≤ N, ∀ j, a (forms j) n = (basis n j : F)) :
    ∃ v : Fin d → F, ∀ n ≤ N, a f n = evaluateFourier basis v n := by
  let E : Matrix (Fin d) (Fin d) F := (firstFourierRows basis).map (fun n => (n : F))
  have hUnit : IsUnit E := by
    apply (Matrix.isUnit_iff_isUnit_det E).2
    change IsUnit ((firstFourierRows basis).map fun n => (n : F)).det
    rw [← Int.cast_det, hRows, Int.cast_one]
    exact isUnit_one
  obtain ⟨U, hU⟩ := hUnit
  let y : Fin d → F := fun i => a f (i.val + 1)
  let x : Fin d → F := (U⁻¹).val.mulVec y
  have he : E.mulVec x = y := by
    dsimp only [x]
    rw [← hU, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  let g : M := ∑ j : Fin d, x j • forms j
  have hg (n : ℕ) (hn : n ≤ N) : a g n = evaluateFourier basis x n := by
    simp only [g, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hCoeff n hn,
      smul_eq_mul, evaluateFourier, mul_comm]
  have hfg : f = g := by
    apply hInjective
    funext i
    have hb : i.val + 1 ≤ N := (Nat.succ_le_of_lt i.isLt).trans hBound
    change a f (i.val + 1) = a g (i.val + 1)
    rw [hg _ hb]
    simpa only [E, y, firstFourierRows, Matrix.mulVec, dotProduct, Matrix.map_apply,
      evaluateFourier] using congrFun he.symm i
  exact ⟨x, fun n hn => by rw [hfg]; exact hg n hn⟩

#print axioms fourierSpanOfInitialCoefficientInjectivity

end K124
