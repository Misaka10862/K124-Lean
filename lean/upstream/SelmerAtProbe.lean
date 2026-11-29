import GaussianGD
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.NumberU3US

set_option maxHeartbeats 4000000

namespace K124

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
  UpperTheory.V.Base UpperTheory.V.Z.J
open scoped BigOperators Cyclotomic

/-- The target trace in the upstream pointwise Selmer inequality. -/
noncomputable def targetTrace
    (Ω K : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (c : Coef ℓ) {N : ℕ} [NeZero N] (e : ℕ)
    (ψ : DirichletCharacter c.O N) (σ : G K Ω) : Qbar ℓ :=
  let χ := Chr.Psi ℓ e (Chr.dirG ℚ Ω ψ) (galEmb ℚ K Ω σ)
  algebraMap c.O (PadicAlgCl ℓ) ((χ : c.O) + 1 + ((χ⁻¹ : c.Oˣ) : c.O))

/-- Unit trace differences at a single probe force the strict Selmer length to vanish. -/
theorem vlenZeroOfUnitTraces
    (pointwise : OneCharU_s)
    (Ω K : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field K] [NumberField K] [IsCMField K] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (c : Coef ℓ) {N : ℕ} [NeZero N] (e : ℕ)
    (ψ : DirichletCharacter c.O N) (hGD : GD Ω K ℓ e ψ)
    (hunramified : eO ℓ c.O = 1) (ι : Qbar ℓ ≃+* ℂ) (σ : G K Ω)
    (hunit : ∀ ρ : G K Ω →* GL (Fin 3) (Qbar ℓ),
      Adm3U_s ι e N ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι e (N * (discr K).natAbs) ρ →
        ‖(ρ σ).val.trace - targetTrace Ω K c e ψ σ‖ = 1) :
    Vlen Ω c e ψ = 0 := by
  let t := targetTrace Ω K c e ψ σ
  have hne : ∀ ρ : G K Ω →* GL (Fin 3) (Qbar ℓ),
      Adm3U_s ι e N ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι e (N * (discr K).natAbs) ρ →
      (ρ σ).val.trace ≠ t := by
    intro ρ hρ ht
    have hu : ‖(ρ σ).val.trace - t‖ = 1 := hunit ρ hρ
    rw [ht, sub_self, norm_zero] at hu
    exact zero_ne_one hu
  obtain ⟨hfinite, X, hadmissible, _, hbound⟩ :=
    pointwise Ω K ℓ c N e ψ hGD ι σ t rfl hne
  have hsum : ∑ ρ ∈ X, vl ℓ ((ρ σ).val.trace - t) = 0 := by
    apply Finset.sum_eq_zero
    intro ρ hρ
    have hu : ‖(ρ σ).val.trace - t‖ = 1 :=
      hunit ρ (hadmissible ρ hρ)
    simp [vl, hu]
  have hn : Vn Ω c e ψ = 0 :=
    le_antisymm (by simpa [hsum] using hbound) (Vn_nonneg Ω c e ψ)
  have hcast : ((Vlen Ω c e ψ).toNat : ℝ) = 0 := by
    simpa [Vn, Chr.nrm, hunramified] using hn
  have hnat : (Vlen Ω c e ψ).toNat = 0 := by exact_mod_cast hcast
  exact (ENat.toNat_eq_zero.mp hnat).resolve_right hfinite

/-- The Gaussian specialization uses the actual modulus-8 Type II predicate. -/
theorem gaussianVlenZero62
    (pointwise : OneCharU_s) (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hlarge : 2 ^ 31 < ℓ) (c : Coef ℓ)
    (hunramified : eO ℓ c.O = 1) (ι : Qbar ℓ ≃+* ℂ) (σ : G GaussianField Ω)
    (hunit : ∀ ρ : G GaussianField Ω →* GL (Fin 3) (Qbar ℓ),
      Adm3U_s ι 62 2 ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι 62 8 ρ →
        ‖(ρ σ).val.trace -
          targetTrace Ω GaussianField c 62 (1 : DirichletCharacter c.O 2) σ‖ = 1) :
    Vlen Ω c 62 (1 : DirichletCharacter c.O 2) = 0 := by
  refine vlenZeroOfUnitTraces pointwise Ω GaussianField c 62 (1 : DirichletCharacter c.O 2)
    (gaussianGD62 Ω ℓ hlarge) hunramified ι σ ?_
  intro ρ hρ
  exact hunit ρ (by simpa [gaussianDiscriminant] using hρ)

#print axioms vlenZeroOfUnitTraces
#print axioms gaussianVlenZero62

end K124
