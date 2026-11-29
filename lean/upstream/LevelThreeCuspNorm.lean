import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.Newform

namespace K124

open UpperHalfPlane OnePoint ModularForm ModularGroup CongruenceSubgroup
  Matrix.SpecialLinearGroup UpperTheory.V.Af
open scoped MatrixGroups ModularForm Manifold

noncomputable section

local notation "Γ₃" => (Gamma 3 : Subgroup (GL (Fin 2) ℝ))
local notation "Γ₁₃" => (Gamma1 3 : Subgroup (GL (Fin 2) ℝ))

theorem three_mem_principalThreePeriods : (3 : ℝ) ∈ Subgroup.strictPeriods Γ₃ := by simp

theorem one_mem_levelThreePeriods : (1 : ℝ) ∈ Subgroup.strictPeriods Γ₁₃ := by simp

/-- Every translate of a level-three cusp form is a cusp form on the
principal congruence subgroup, which is normal in the modular group. -/
def principalThreeTranslate {k : ℤ} (f : CuspForm Γ₁₃ k) (γ : SL(2, ℤ)) : CuspForm Γ₃ k where
  toFun := ⇑f ∣[k] γ
  slash_action_eq' A hA := by
    rcases hA with ⟨δ, hδ, rfl⟩
    have hconj : γ * δ * γ⁻¹ ∈ Gamma 3 := (Gamma_normal 3).conj_mem δ hδ γ
    have h1 : γ * δ * γ⁻¹ ∈ Gamma1 3 := by
      obtain ⟨ha, _, hc, hd⟩ := Gamma_mem.mp hconj
      exact (Gamma1_mem 3 _).mpr ⟨ha, hd, hc⟩
    have hfix : ⇑f ∣[k] (γ * δ * γ⁻¹) = ⇑f :=
      SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem (mapGL ℝ) h1)
    change (⇑f ∣[k] γ) ∣[k] δ = ⇑f ∣[k] γ
    rw [← SlashAction.slash_mul,
      show γ * δ = (γ * δ * γ⁻¹) * γ by simp, SlashAction.slash_mul, hfix]
  holo' := by
    change MDiff (⇑f ∣[k] (γ : GL (Fin 2) ℝ))
    exact (CuspFormClass.holo f).slash k (γ : GL (Fin 2) ℝ)
  zero_at_cusps' {c} hc A hA := by
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ₃).mp hc
    have hγc : IsCusp ((γ : GL (Fin 2) ℝ) • c) Γ₁₃ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ₁₃).mpr (hc'.smul_of_mem hγ)
    change IsZeroAtImInfty ((⇑f ∣[k] γ) ∣[k] A)
    rw [SL_slash, ← SlashAction.slash_mul]
    exact f.zero_at_cusps' hγc _ (by rw [mul_smul, hA])

@[simp]
theorem principalThreeTranslate_coe {k : ℤ} (f : CuspForm Γ₁₃ k) (γ : SL(2, ℤ)) :
    (principalThreeTranslate f γ : ℍ → ℂ) = ⇑f ∣[k] γ := rfl

private theorem squareLevelThreeInvariant {k : ℕ} {χ : DirichletCharacter ℂ 3}
    (f : CuspForm Γ₁₃ (k : ℤ)) (hf : HasChar k χ f) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 3) : (⇑f * ⇑f) ∣[(k : ℤ) + k] γ = ⇑f * ⇑f := by
  have hne : (γ 1 1 : ZMod 3) ≠ 0 := by
    intro hz
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = (1 : ℤ) := by
      simpa only [Matrix.det_fin_two] using γ.2
    have hcast := congrArg (fun x : ℤ => (x : ZMod 3)) hdet
    push_cast at hcast
    simp [hz, Gamma0_mem.mp hγ] at hcast
  have hsq : (γ 1 1 : ZMod 3) ^ 2 = 1 :=
    (by decide : ∀ z : ZMod 3, z ≠ 0 → z ^ 2 = 1) _ hne
  have hχ : χ (γ 1 1 : ZMod 3) ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
  rw [mul_slash_SL2, hf γ hγ]
  ext z : 1
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = χ (γ 1 1 : ZMod 3) ^ 2 * (f z * f z) := by ring
    _ = f z * f z := by rw [hχ, one_mul]

private def levelThreeProduct (w : ℤ) (g : ℍ → ℂ) : ℍ → ℂ :=
  g * (g ∣[w] S) * (g ∣[w] (S * T)) * (g ∣[w] (S * T * T))

private theorem slashCosetEq {w : ℤ} {g : ℍ → ℂ}
    (hg : ∀ γ ∈ Gamma0 3, g ∣[w] γ = g) {a b : SL(2, ℤ)}
    (h : a * b⁻¹ ∈ Gamma0 3) : g ∣[w] a = g ∣[w] b := by
  calc
    g ∣[w] a = g ∣[w] ((a * b⁻¹) * b) := by simp
    _ = g ∣[w] b := by rw [SlashAction.slash_mul, hg _ h]

private theorem levelThreeProductInvariant {w : ℤ} {g : ℍ → ℂ}
    (hg : ∀ γ ∈ Gamma0 3, g ∣[w] γ = g) :
    ∀ γ : SL(2, ℤ), levelThreeProduct w g ∣[w + w + w + w] γ = levelThreeProduct w g := by
  apply SlashInvariantForm.slash_action_generators_SL2Z
  · have h0 : g ∣[w] (S * S) = g := by
      apply hg
      norm_num [Gamma0_mem, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
        Matrix.mul_fin_two]
    have h1 : g ∣[w] (S * T * S) = g ∣[w] (S * T * T) := by
      apply slashCosetEq hg
      norm_num [Gamma0_mem, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        ModularGroup.coe_S, ModularGroup.coe_T, Matrix.adjugate_fin_two, Matrix.mul_fin_two]
      decide
    have h2 : g ∣[w] (S * T * T * S) = g ∣[w] (S * T) := by
      apply slashCosetEq hg
      norm_num [Gamma0_mem, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        ModularGroup.coe_S, ModularGroup.coe_T, Matrix.adjugate_fin_two, Matrix.mul_fin_two]
      decide
    simp only [levelThreeProduct, mul_slash_SL2, ← SlashAction.slash_mul, h0, h1, h2]
    ac_rfl
  · have h0 : g ∣[w] T = g := hg _ (by norm_num [Gamma0_mem, ModularGroup.coe_T])
    have h1 : g ∣[w] (S * T * T * T) = g ∣[w] S := by
      apply slashCosetEq hg
      norm_num [Gamma0_mem, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        ModularGroup.coe_S, ModularGroup.coe_T, Matrix.adjugate_fin_two, Matrix.mul_fin_two]
      decide
    simp only [levelThreeProduct, mul_slash_SL2, ← SlashAction.slash_mul, h0, h1]
    ac_rfl

private def translatedSquare {k : ℤ} (f : CuspForm Γ₁₃ k) (γ : SL(2, ℤ)) :
    ModularForm Γ₃ (k + k) :=
  let g := ModularFormClass.modularForm (principalThreeTranslate f γ)
  g.mul g

private def principalThreeProduct {k : ℤ} (f : CuspForm Γ₁₃ k) :
    ModularForm Γ₃ ((k + k) + (k + k) + (k + k) + (k + k)) :=
  (((translatedSquare f 1).mul (translatedSquare f S)).mul
    (translatedSquare f (S * T))).mul (translatedSquare f (S * T * T))

/-- The product of the four squared weight-`k` translates is a level-one
modular form of weight `8k`. -/
def levelThreeCuspNorm {k : ℕ} {χ : DirichletCharacter ℂ 3}
    (f : CuspForm Γ₁₃ (k : ℤ)) (hf : HasChar k χ f) :
    ModularForm 𝒮ℒ (((k : ℤ) + k) + (k + k : ℤ) + (k + k : ℤ) + (k + k : ℤ)) where
  toFun := principalThreeProduct f
  slash_action_eq' A hA := by
    rcases hA with ⟨γ, rfl⟩
    have hsquare (δ : SL(2, ℤ)) : (translatedSquare f δ : ℍ → ℂ) =
        (⇑f * ⇑f) ∣[(k : ℤ) + k] δ := by
      rw [mul_slash_SL2]
      rfl
    have hfun : (principalThreeProduct f : ℍ → ℂ) =
        levelThreeProduct ((k : ℤ) + k) (⇑f * ⇑f) := by
      simp only [principalThreeProduct, ModularForm.coe_mul, hsquare, SlashAction.slash_one,
        levelThreeProduct]
    change ((principalThreeProduct f : ℍ → ℂ) ∣[_] (γ : GL (Fin 2) ℝ)) =
      (principalThreeProduct f : ℍ → ℂ)
    rw [hfun, ← SL_slash]
    exact levelThreeProductInvariant (squareLevelThreeInvariant f hf) γ
  holo' := (principalThreeProduct f).holo'
  bdd_at_cusps' hc := (principalThreeProduct f).bdd_at_cusps'
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ₃).mpr hc)

theorem qExpansionThreeOfCuspNorm {k : ℕ} {χ : DirichletCharacter ℂ 3}
    (f : CuspForm Γ₁₃ (k : ℤ)) (hf : HasChar k χ f) :
    qExpansion 3 (levelThreeCuspNorm f hf) =
      (qExpansion 3 (principalThreeTranslate f 1) * qExpansion 3 (principalThreeTranslate f 1)) *
      (qExpansion 3 (principalThreeTranslate f S) * qExpansion 3 (principalThreeTranslate f S)) *
      (qExpansion 3 (principalThreeTranslate f (S * T)) *
        qExpansion 3 (principalThreeTranslate f (S * T))) *
      (qExpansion 3 (principalThreeTranslate f (S * T * T)) *
        qExpansion 3 (principalThreeTranslate f (S * T * T))) := by
  change qExpansion 3 (principalThreeProduct f) = _
  simp only [principalThreeProduct, translatedSquare,
    ModularForm.qExpansion_mul (by norm_num : 0 < (3 : ℝ)) three_mem_principalThreePeriods]
  rfl

#print axioms levelThreeCuspNorm
#print axioms qExpansionThreeOfCuspNorm

end

end K124
