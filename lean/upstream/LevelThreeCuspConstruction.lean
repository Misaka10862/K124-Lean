import LevelThreeEtaModularity
import LevelThreeEtaAtZero

namespace K124

open UpperHalfPlane ModularForm CongruenceSubgroup ModularGroup
  Matrix.SpecialLinearGroup UpperTheory.V.Af OnePoint Filter
open scoped MatrixGroups ModularForm Manifold Topology

noncomputable section

local notation "Γ₁₃" => (Gamma1 3 : Subgroup (GL (Fin 2) ℝ))

private def cuspRepresentative : Fin 4 → SL(2, ℤ) := ![1, S, S * T, S * T * T]

private theorem levelThreeCuspCosets (γ : SL(2, ℤ)) :
    ∃ (δ : Gamma0 3) (i : Fin 4), γ = (δ : SL(2, ℤ)) * cuspRepresentative i := by
  have hc : ∀ c d : ZMod 3, ∃ i : Fin 4,
      c * ((cuspRepresentative i)⁻¹ 0 0 : ZMod 3) +
        d * ((cuspRepresentative i)⁻¹ 1 0 : ZMod 3) = 0 := by decide
  obtain ⟨i, hi⟩ := hc (γ 1 0) (γ 1 1)
  have hδ : γ * (cuspRepresentative i)⁻¹ ∈ Gamma0 3 := by
    rw [Gamma0_mem]
    rw [Matrix.SpecialLinearGroup.coe_mul, (Matrix.two_mul_expl γ.1 ((cuspRepresentative i)⁻¹).1).2.2.1]
    push_cast
    exact hi
  refine ⟨⟨γ * (cuspRepresentative i)⁻¹, hδ⟩, i, ?_⟩
  change γ = (γ * (cuspRepresentative i)⁻¹) * cuspRepresentative i
  simp

private theorem levelThreeAtAllCusps {k : ℕ} {χ : DirichletCharacter ℂ 3} {f : ℍ → ℂ}
    (hχ : HasChar k χ f) (P : (ℍ → ℂ) → Prop)
    (hScale : ∀ (a : ℂ) {g : ℍ → ℂ}, P g → P (a • g))
    (hTranslate : ∀ {g : ℍ → ℂ}, P g → P (g ∣[(k : ℤ)] T))
    (hAtInfty : P f) (hAtZero : P (f ∣[(k : ℤ)] S)) (γ : SL(2, ℤ)) :
    P (f ∣[(k : ℤ)] γ) := by
  obtain ⟨δ, i, hγ⟩ := levelThreeCuspCosets γ
  rw [hγ, SlashAction.slash_mul, hχ δ δ.property, ModularForm.SL_smul_slash]
  apply hScale
  fin_cases i
  · change P (f ∣[(k : ℤ)] (1 : SL(2, ℤ)))
    simpa using hAtInfty
  · exact hAtZero
  · change P (f ∣[(k : ℤ)] (S * T))
    rw [SlashAction.slash_mul]
    exact hTranslate hAtZero
  · change P (f ∣[(k : ℤ)] (S * T * T))
    rw [SlashAction.slash_mul, SlashAction.slash_mul]
    exact hTranslate (hTranslate hAtZero)

private theorem levelThreeTLowerZero : ((T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  simp [ModularGroup.coe_T]

private theorem slashInvariantOnLevelThree {k : ℕ} {χ : DirichletCharacter ℂ 3} {f : ℍ → ℂ}
    (hχ : HasChar k χ f) (A : GL (Fin 2) ℝ) (hA : A ∈ Γ₁₃) : f ∣[(k : ℤ)] A = f := by
  rcases hA with ⟨γ, hγ, rfl⟩
  obtain ⟨_, hd, hc⟩ := (Gamma1_mem 3 γ).mp hγ
  change f ∣[(k : ℤ)] γ = f
  rw [hχ γ (Gamma0_mem.mpr hc), hd, map_one, one_smul]

def levelThreeModularOfTwoCusps {k : ℕ} {χ : DirichletCharacter ℂ 3} {f : ℍ → ℂ}
    (hχ : HasChar k χ f) (hHol : MDiff f) (hAtInfty : IsBoundedAtImInfty f)
    (hAtZero : IsBoundedAtImInfty (f ∣[(k : ℤ)] S)) : ModularForm Γ₁₃ (k : ℤ) where
  toFun := f
  slash_action_eq' := slashInvariantOnLevelThree hχ
  holo' := hHol
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    refine levelThreeAtAllCusps hχ IsBoundedAtImInfty ?_ ?_ hAtInfty hAtZero γ
    · intro a g hg
      change (fun z => a * g z) =O[atImInfty] (1 : ℍ → ℝ)
      exact Asymptotics.IsBigO.const_mul_left hg _
    · intro g hg
      rw [SL_slash]
      exact IsBoundedAtImInfty.slash (k : ℤ) levelThreeTLowerZero hg

def levelThreeCuspOfTwoCusps {k : ℕ} {χ : DirichletCharacter ℂ 3} {f : ℍ → ℂ}
    (hχ : HasChar k χ f) (hHol : MDiff f) (hAtInfty : IsZeroAtImInfty f)
    (hAtZero : IsZeroAtImInfty (f ∣[(k : ℤ)] S)) : CuspForm Γ₁₃ (k : ℤ) where
  toFun := f
  slash_action_eq' := slashInvariantOnLevelThree hχ
  holo' := hHol
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    refine levelThreeAtAllCusps hχ IsZeroAtImInfty ?_ ?_ hAtInfty hAtZero γ
    · intro a g hg
      exact hg.smul a
    · intro g hg
      rw [SL_slash]
      exact IsZeroAtImInfty.slash (k : ℤ) levelThreeTLowerZero hg

def levelThreeEta0Modular : ModularForm Γ₁₃ 3 := levelThreeModularOfTwoCusps
  levelThreeEta0HasChar levelThreeEta0Holo (levelThreeEta0AtInfty.isBigO_one ℝ)
  levelThreeEta0ZeroAtCuspZero.boundedAtFilter

def levelThreeEta1Modular : ModularForm Γ₁₃ 3 := levelThreeModularOfTwoCusps
  levelThreeEta1HasChar levelThreeEta1Holo (levelThreeEta1AtInfty.isBigO_one ℝ)
  levelThreeEta1BoundedAtCuspZero

private theorem etaProductHasChar : HasChar 6 (levelThreeOddCharacter ^ 2)
    (levelThreeEta0 * levelThreeEta1) := by
  intro γ hγ
  change (levelThreeEta0 * levelThreeEta1) ∣[(3 + 3 : ℤ)] γ = _
  rw [mul_slash_SL2]
  change (levelThreeEta0 ∣[((3 : ℕ) : ℤ)] γ) * (levelThreeEta1 ∣[((3 : ℕ) : ℤ)] γ) = _
  rw [levelThreeEta0HasChar γ hγ, levelThreeEta1HasChar γ hγ]
  ext z : 1
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, pow_two, MulChar.mul_apply]
  ring

def levelThreeEtaSixCusp : CuspForm Γ₁₃ 6 := by
  refine levelThreeCuspOfTwoCusps etaProductHasChar (levelThreeEta0Holo.mul levelThreeEta1Holo) ?_ ?_
  · change Tendsto (fun z : ℍ => levelThreeEta0 z * levelThreeEta1 z) atImInfty (𝓝 0)
    simpa only [mul_zero] using levelThreeEta0AtInfty.mul levelThreeEta1AtInfty
  · change IsZeroAtImInfty ((levelThreeEta0 * levelThreeEta1) ∣[(3 + 3 : ℤ)] S)
    rw [mul_slash_SL2]
    exact levelThreeEta0ZeroAtCuspZero.mul_boundedAtFilter levelThreeEta1BoundedAtCuspZero

#print axioms levelThreeModularOfTwoCusps
#print axioms levelThreeCuspOfTwoCusps
#print axioms levelThreeEtaSixCusp

end

end K124
