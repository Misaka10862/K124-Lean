import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.Newform
import Mathlib.Tactic.Ring

namespace K124

open UpperTheory.V.Af UpperHalfPlane OnePoint CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

private theorem gammaOneLeOfDvd {M N : ℕ} (h : M ∣ N) : Gamma1 N ≤ Gamma1 M := by
  intro γ hγ
  obtain ⟨ha, hd, hc⟩ := (Gamma1_mem N γ).mp hγ
  let r := ZMod.castHom h (ZMod M)
  apply (Gamma1_mem M γ).mpr
  exact ⟨by simpa only [r, map_intCast, map_one] using congrArg r ha,
    by simpa only [r, map_intCast, map_one] using congrArg r hd,
    by simpa only [r, map_intCast, map_zero] using congrArg r hc⟩

/-- A cusp form keeps its function and Fourier coefficients when viewed
at any positive multiple of its level. -/
def cuspFormAtDivisibleLevel {M N : ℕ} [NeZero M] [NeZero N] {k : ℤ}
    (h : M ∣ N) (f : CuspForm (Gamma1 M) k) : CuspForm (Gamma1 N) k where
  toFun := f
  slash_action_eq' A hA := by
    rcases hA with ⟨γ, hγ, rfl⟩
    exact SlashInvariantForm.slash_action_eqn f _
      (Subgroup.mem_map_of_mem (mapGL ℝ) (gammaOneLeOfDvd h hγ))
  holo' := f.holo'
  zero_at_cusps' {c} hc A hA := by
    have hSL := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
      (Gamma1 N : Subgroup (GL (Fin 2) ℝ))).mp hc
    have hM := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
      (Gamma1 M : Subgroup (GL (Fin 2) ℝ))).mpr hSL
    exact f.zero_at_cusps' hM A hA

@[simp] theorem cuspFormAtDivisibleLevel_coe {M N : ℕ} [NeZero M] [NeZero N] {k : ℤ}
    (h : M ∣ N) (f : CuspForm (Gamma1 M) k) :
    (cuspFormAtDivisibleLevel h f : ℍ → ℂ) = f := rfl

private theorem gammaZeroDLowerCoprime {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    IsCoprime (γ 1 1 : ℤ) (N : ℤ) := by
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp (Gamma0_mem.mp hγ)
  refine ⟨γ 0 0, -(γ 0 1 * u), ?_⟩
  calc
    _ = γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 := by rw [hu]; ring
    _ = 1 := by simpa only [Matrix.det_fin_two] using γ.property

/-- Raising the level replaces the nebentypus by its induced character. -/
theorem hasCharOfDivisibleLevel {M N k : ℕ} {χ : DirichletCharacter ℂ M}
    {f : ℍ → ℂ} (h : M ∣ N) (hf : HasChar k χ f) :
    HasChar k (DirichletCharacter.changeLevel h χ) f := by
  intro γ hγ
  have hM : γ ∈ Gamma0 M := Gamma0_mem.mpr (by
    have h' := congrArg (ZMod.castHom h (ZMod M)) (Gamma0_mem.mp hγ)
    simpa only [map_intCast, map_zero] using h')
  rw [hf γ hM, DirichletCharacter.changeLevel_eq_cast_of_dvd' χ h (gammaZeroDLowerCoprime hγ)]

#print axioms cuspFormAtDivisibleLevel
#print axioms hasCharOfDivisibleLevel

end K124
