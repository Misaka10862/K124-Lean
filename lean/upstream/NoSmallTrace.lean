import SelmerAtProbe

set_option maxHeartbeats 4000000

namespace K124

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
  UpperTheory.V.Base UpperTheory.V.Z.J
open scoped BigOperators Cyclotomic

section
variable (pointwise : OneCharU_s)
  (Ω K : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
  [Field K] [NumberField K] [IsCMField K] [Algebra K Ω] [IsAlgClosure K Ω]
  {ℓ : ℕ} [Fact ℓ.Prime] (c : Coef ℓ) {N : ℕ} [NeZero N] (e : ℕ)
  (ψ : DirichletCharacter c.O N) (hGD : GD Ω K ℓ e ψ)
  (hunramified : eO ℓ c.O = 1) (ι : Qbar ℓ ≃+* ℂ) (σ : G K Ω)

include pointwise hGD hunramified

/-- The pointwise estimate only needs the absence of a trace difference of
norm less than one. -/
theorem vlenZeroOfTraceNormLowerBound
    (hlower : ∀ ρ : G K Ω →* GL (Fin 3) (Qbar ℓ),
      Adm3U_s ι e N ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι e (N * (discr K).natAbs) ρ →
        1 ≤ ‖(ρ σ).val.trace - targetTrace Ω K c e ψ σ‖) :
    Vlen Ω c e ψ = 0 := by
  let t := targetTrace Ω K c e ψ σ
  have hne : ∀ ρ : G K Ω →* GL (Fin 3) (Qbar ℓ),
      Adm3U_s ι e N ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι e (N * (discr K).natAbs) ρ →
      (ρ σ).val.trace ≠ t := by
    intro ρ hρ ht
    have hu : 1 ≤ ‖(ρ σ).val.trace - t‖ := hlower ρ hρ
    rw [ht, sub_self, norm_zero] at hu
    exact not_le_of_gt zero_lt_one hu
  obtain ⟨hfinite, X, hadmissible, _, hbound⟩ :=
    pointwise Ω K ℓ c N e ψ hGD ι σ t rfl hne
  have hℓ : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have hsum : ∑ ρ ∈ X, vl ℓ ((ρ σ).val.trace - t) ≤ 0 := by
    apply Finset.sum_nonpos
    intro ρ hρ
    have hu : 1 ≤ ‖(ρ σ).val.trace - t‖ :=
      hlower ρ (hadmissible ρ hρ)
    exact neg_nonpos.mpr (Real.logb_nonneg hℓ hu)
  have hzero : Vn Ω c e ψ = 0 :=
    le_antisymm (hbound.trans (mul_nonpos_of_nonneg_of_nonpos zero_le_two hsum))
      (Vn_nonneg Ω c e ψ)
  have hcast : ((Vlen Ω c e ψ).toNat : ℝ) = 0 := by
    simpa [Vn, Chr.nrm, hunramified] using hzero
  have hnat : (Vlen Ω c e ψ).toNat = 0 := by exact_mod_cast hcast
  exact (ENat.toNat_eq_zero.mp hnat).resolve_right hfinite

/-- The exact separate-probe implication used before taking the gcd. -/
theorem smallTraceWitnessOfNonzeroVlen (hnonzero : Vlen Ω c e ψ ≠ 0) :
    ∃ ρ : G K Ω →* GL (Fin 3) (Qbar ℓ),
      (Adm3U_s ι e N ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι e (N * (discr K).natAbs) ρ) ∧
        ‖(ρ σ).val.trace - targetTrace Ω K c e ψ σ‖ < 1 := by
  by_contra hnone
  apply hnonzero
  refine vlenZeroOfTraceNormLowerBound pointwise Ω K c e ψ hGD hunramified ι σ ?_
  intro ρ hρ
  exact le_of_not_gt (fun hlt => hnone ⟨ρ, hρ, hlt⟩)

end

#print axioms vlenZeroOfTraceNormLowerBound
#print axioms smallTraceWitnessOfNonzeroVlen

end K124
