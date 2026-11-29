import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.Newform

namespace K124

open UpperHalfPlane OnePoint ModularForm ModularGroup CongruenceSubgroup
  Matrix.SpecialLinearGroup UpperTheory.V.Af
open scoped BigOperators MatrixGroups ModularForm Manifold

noncomputable section

theorem level_mem_principal_periods (N : ℕ) :
    (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp

/-- Every integral translate of a Gamma1 cusp form remains a cusp
form on the normal principal subgroup at the same level. -/
def principalLevelTranslate {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm (Gamma1 N) k) (γ : SL(2, ℤ)) : CuspForm (Gamma N) k where
  toFun := ⇑f ∣[k] γ
  slash_action_eq' A hA := by
    rcases hA with ⟨δ, hδ, rfl⟩
    have hconj : γ * δ * γ⁻¹ ∈ Gamma N := (Gamma_normal N).conj_mem δ hδ γ
    have h1 : γ * δ * γ⁻¹ ∈ Gamma1 N := by
      obtain ⟨ha, _, hc, hd⟩ := Gamma_mem.mp hconj
      exact (Gamma1_mem N _).mpr ⟨ha, hd, hc⟩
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
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Gamma N)).mp hc
    have hγc : IsCusp ((γ : GL (Fin 2) ℝ) • c) (Gamma1 N) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Gamma1 N)).mpr (hc'.smul_of_mem hγ)
    change IsZeroAtImInfty ((⇑f ∣[k] γ) ∣[k] A)
    rw [SL_slash, ← SlashAction.slash_mul]
    exact f.zero_at_cusps' hγc _ (by rw [mul_smul, hA])

@[simp] theorem principalLevelTranslate_coe {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm (Gamma1 N) k) (γ : SL(2, ℤ)) :
    (principalLevelTranslate f γ : ℍ → ℂ) = ⇑f ∣[k] γ := rfl

theorem qExpansionOfPrincipalTranslateNeZero {N : ℕ} [NeZero N] (hN : 0 < N) {k : ℤ}
    {f : CuspForm (Gamma1 N) k} (hf : f ≠ 0) (γ : SL(2, ℤ)) :
    qExpansion (N : ℝ) (principalLevelTranslate f γ) ≠ 0 := by
  intro h
  let g : ModularForm (Gamma N) k := ModularFormClass.modularForm (principalLevelTranslate f γ)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hg : g = 0 :=
    (ModularForm.qExpansion_eq_zero_iff hN' (level_mem_principal_periods N) g).mp h
  have hfun : (⇑f ∣[k] γ) = (0 : ℍ → ℂ) := by
    change (g : ℍ → ℂ) = 0
    rw [hg]
    rfl
  apply hf
  have hzero := (SlashAction.slash_eq_zero_iff k γ (⇑f)).mp hfun
  exact CuspForm.ext fun z => congrFun hzero z

set_option maxHeartbeats 2000000 in
/-- The squared norm over certified right-coset permutations gives
a level-one form and the explicit product of q-expansions at period N. -/
theorem existsLevelOneSquareNorm {N k m : ℕ} [NeZero N]
    (hN : 0 < N) (R : Fin m → SL(2, ℤ)) (σS σT : Equiv.Perm (Fin m))
    (hS : ∀ i, R i * S * (R (σS i))⁻¹ ∈ Gamma0 N)
    (hT : ∀ i, R i * T * (R (σT i))⁻¹ ∈ Gamma0 N)
    {χ : DirichletCharacter ℂ N} (f : CuspForm (Gamma1 N) (k : ℤ)) (hf : HasChar k χ f)
    (hχ : ∀ γ ∈ Gamma0 N, (χ (γ 1 1 : ZMod N)) ^ (2 : ℕ) = 1) :
    ∃ F : ModularForm 𝒮ℒ (((k : ℤ) + k) * (m : ℤ)),
      qExpansion (N : ℝ) F = ∏ i, (qExpansion (N : ℝ) (principalLevelTranslate f (R i))) ^ (2 : ℕ) := by
  classical
  let w : ℤ := (k : ℤ) + k
  let g : ℍ → ℂ := ⇑f * ⇑f
  have hg (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) : g ∣[w] γ = g := by
    change (⇑f * ⇑f) ∣[(k : ℤ) + k] γ = ⇑f * ⇑f
    rw [mul_slash_SL2, hf γ hγ]
    ext z : 1
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = (χ (γ 1 1 : ZMod N)) ^ 2 * (f z * f z) := by ring
      _ = _ := by rw [hχ γ hγ, one_mul]
  let p (i : Fin m) := ModularFormClass.modularForm (principalLevelTranslate f (R i))
  let A (i : Fin m) : ModularForm (Gamma N) w := (p i).mul (p i)
  let Q (i : Fin m) := (qExpansion (N : ℝ) (principalLevelTranslate f (R i))) ^ (2 : ℕ)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hA (i : Fin m) : (A i : ℍ → ℂ) = g ∣[w] R i := by
    change (p i : ℍ → ℂ) * (p i : ℍ → ℂ) = _
    change _ = (⇑f * ⇑f) ∣[(k : ℤ) + k] R i
    rw [mul_slash_SL2] <;> rfl
  have hQ (i : Fin m) : qExpansion (N : ℝ) (A i) = Q i := by
    change qExpansion (N : ℝ) ((p i).mul (p i)) = _
    rw [ModularForm.qExpansion_mul hN' (level_mem_principal_periods N)]
    change _ = (qExpansion (N : ℝ) (p i)) ^ (2 : ℕ)
    rw [pow_two]
  have build (J : Finset (Fin m)) :
      ∃ P : ModularForm (Gamma N) (w * (J.card : ℤ)),
        (P : ℍ → ℂ) = ∏ i ∈ J, g ∣[w] R i ∧
        qExpansion (N : ℝ) P = ∏ i ∈ J, Q i := by
    induction J using Finset.induction_on with
    | empty =>
      have hWeight : w * ((∅ : Finset (Fin m)).card : ℤ) = 0 := by simp
      refine ⟨ModularForm.mcast hWeight.symm (1 : ModularForm (Gamma N) 0) rfl, ?_, ?_⟩
      · rw [Finset.prod_empty]
        exact ModularForm.one_coe_eq_one
      · rw [Finset.prod_empty]
        exact qExpansion_one _
    | @insert i J hi ih =>
      obtain ⟨P, hp, hq⟩ := ih
      rw [Finset.card_insert_of_notMem hi, Nat.cast_succ, mul_add, mul_one, add_comm (w * (J.card : ℤ)) w]
      refine ⟨(A i).mul P, ?_, ?_⟩
      · rw [ModularForm.coe_mul, hA i, hp, Finset.prod_insert hi]
      · rw [ModularForm.qExpansion_mul hN' (level_mem_principal_periods N), hQ i, hq, Finset.prod_insert hi]
  obtain ⟨P₀, hp₀, hq₀⟩ := build Finset.univ
  have hm : w * ((Finset.univ : Finset (Fin m)).card : ℤ) = w * (m : ℤ) := by simp
  let P := ModularForm.mcast hm P₀ rfl
  have hp : (P : ℍ → ℂ) = ∏ i, g ∣[w] R i := hp₀
  have hq : qExpansion (N : ℝ) P = ∏ i, Q i := hq₀
  have hmove (a : SL(2, ℤ)) (σ : Equiv.Perm (Fin m))
      (ha : ∀ i, R i * a * (R (σ i))⁻¹ ∈ Gamma0 N) :
      (P : ℍ → ℂ) ∣[w * (m : ℤ)] a = P := by
    have hProd :
        (∏ i, g ∣[w] R i) ∣[w * (m : ℤ)] a = ∏ i, (g ∣[w] R i) ∣[w] a := by
      have hdet : (Matrix.GeneralLinearGroup.det (a : GL (Fin 2) ℝ)).val = 1 := by
        change (Matrix.GeneralLinearGroup.det (mapGL ℝ a)).val = 1
        rw [Matrix.SpecialLinearGroup.det_mapGL, Units.val_one]
      have he := ModularForm.prod_slash (k := w) (g := (a : GL (Fin 2) ℝ))
        (s := Finset.univ) (f := fun i => g ∣[w] R i)
      rw [hdet, abs_one, one_zpow, one_smul] at he
      simpa only [← SL_slash, Finset.card_univ, Fintype.card_fin] using he
    have he (i : Fin m) : (g ∣[w] R i) ∣[w] a = g ∣[w] R (σ i) := by
      rw [← SlashAction.slash_mul]
      calc
        _ = g ∣[w] ((R i * a * (R (σ i))⁻¹) * R (σ i)) := by simp
        _ = _ := by rw [SlashAction.slash_mul, hg _ (ha i)]
    rw [hp, hProd]
    simp_rw [he]
    exact Equiv.prod_comp σ (fun i => g ∣[w] R i)
  have hfix : ∀ a : SL(2, ℤ), (P : ℍ → ℂ) ∣[w * (m : ℤ)] a = P :=
    SlashInvariantForm.slash_action_generators_SL2Z (hmove S σS hS) (hmove T σT hT)
  refine ⟨{ toFun := P
            slash_action_eq' := ?_
            holo' := P.holo'
            bdd_at_cusps' := ?_ }, hq⟩
  · rintro _ ⟨a, rfl⟩
    change (P : ℍ → ℂ) ∣[w * (m : ℤ)] a = (P : ℍ → ℂ)
    exact hfix a
  · intro c hc
    exact P.bdd_at_cusps' ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Gamma N)).mpr hc)

#print axioms principalLevelTranslate
#print axioms existsLevelOneSquareNorm

end

end K124
