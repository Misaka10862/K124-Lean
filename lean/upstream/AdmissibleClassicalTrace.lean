import SpectralAlgebra
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.AutomorphyLifting.AutomorphyDescent.AutNewformW

set_option maxHeartbeats 4000000

namespace K124

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af
  UpperTheory.V.Base UpperTheory.V.U3 UpperTheory.V.Z.Win

private theorem traceConjugateFinThree {F : Type*} [Field F] (g A : GL (Fin 3) F) :
    ((g * A * g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F).trace =
      (A : Matrix (Fin 3) (Fin 3) F).trace := by
  rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, ← mul_assoc,
    inv_mul_cancel, one_mul]

/-- The Type II witness from the actual upstream admissibility predicate. Its
newform, level and determinant data accompany the squared Frobenius formula. -/
theorem admissibleTypeIITraceSquare
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) (e M : ℕ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (h : UpperTheory.V.Z.Win.Dn.Adm2A ι e M ρ) :
    ∃ W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ),
      (∃ f : Newform (2 * e + 1), f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(e : ℤ))))) ∧
      Level ℓ M ![(e : ℤ), -(e : ℤ)] W ∧
      IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W) ∧
      ∀ (σ : G K Ω) (τ : G ℚ Ω), W (σ.restrictScalars ℚ) = W τ ^ 2 →
        (ρ σ).val.trace =
          1 + (W τ).val.trace ^ 2 -
            2 * (W τ).val.det := by
  unfold UpperTheory.V.Z.Win.Dn.Adm2A at h
  rcases h with ⟨W, _, ⟨hf, _⟩, hlevel, hdet, g, hg⟩
  refine ⟨W, hf, hlevel, hdet, ?_⟩
  intro σ τ hσ
  have htrace := congrArg Matrix.trace (hg σ)
  rw [traceConjugateFinThree] at htrace
  have hplus : (ρ σ).val.trace =
      1 + (W (σ.restrictScalars ℚ)).val.trace := by
    rw [htrace]
    simp [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  rw [hplus, hσ, Units.val_pow_eq_pow_val, traceSquareFinTwo]
  ring

#print axioms admissibleTypeIITraceSquare

end K124
