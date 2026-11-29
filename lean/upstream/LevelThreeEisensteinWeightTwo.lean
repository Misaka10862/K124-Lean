import LevelThreeCuspConstruction
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable

namespace K124

open UpperHalfPlane hiding I
open Complex ModularForm ModularGroup CongruenceSubgroup EisensteinSeries UpperTheory.V.Af Filter
open scoped MatrixGroups ModularForm Manifold Topology

noncomputable section

def levelThreeEisensteinTwo (z : ℍ) : ℂ := (3 * E2 (scaleThree z) - E2 z) / 2

private def conjugateScaleThree (γ : SL(2, ℤ)) (c : ℤ) (hc : γ 1 0 = 3 * c) : SL(2, ℤ) :=
  ⟨!![γ 0 0, 3 * γ 0 1; c, γ 1 1], by
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using γ.2
    rw [Matrix.det_fin_two]
    change γ 0 0 * γ 1 1 - (3 * γ 0 1) * c = 1
    rw [hc] at hdet
    linear_combination hdet⟩

private theorem scaleThreeDenom (γ : SL(2, ℤ)) (c : ℤ) (hc : γ 1 0 = 3 * c) (z : ℍ) :
    denom (conjugateScaleThree γ c hc) (scaleThree z) = denom γ z := by
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
  change (c : ℂ) * (3 * (z : ℂ)) + (γ 1 1 : ℂ) = (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)
  rw [hc]
  push_cast
  ring

private theorem scaleThreeSLAction (γ : SL(2, ℤ)) (c : ℤ) (hc : γ 1 0 = 3 * c) (z : ℍ) :
    scaleThree (γ • z) = conjugateScaleThree γ c hc • scaleThree z := by
  rw [UpperHalfPlane.ext_iff, coe_scaleThree, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp [conjugateScaleThree, hc]
  ring

private theorem e2AtSL (γ : SL(2, ℤ)) (z : ℍ) :
    E2 (γ • z) = (E2 z - (1 / (2 * riemannZeta 2)) * D2 γ z) * denom γ z ^ (2 : ℕ) := by
  have he := congrFun (E2_slash_action γ) z
  rw [SL_slash_apply, show (- (2 : ℤ)) = -(↑(2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast] at he
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
  exact (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (denom_ne_zero γ z))).mp he

private theorem e2ScaleCorrection (γ : SL(2, ℤ)) (c : ℤ) (hc : γ 1 0 = 3 * c) (z : ℍ) :
    D2 γ z = 3 * D2 (conjugateScaleThree γ c hc) (scaleThree z) := by
  rw [D2, D2, scaleThreeDenom]
  simp [conjugateScaleThree, hc, mul_div_assoc]
  ring

theorem levelThreeEisensteinTwoInvariant (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 3) :
    levelThreeEisensteinTwo ∣[(2 : ℤ)] γ = levelThreeEisensteinTwo := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (Gamma0_mem.mp hγ)
  ext z : 1
  rw [SL_slash_apply, levelThreeEisensteinTwo, scaleThreeSLAction γ c hc,
    e2AtSL (conjugateScaleThree γ c hc) (scaleThree z), scaleThreeDenom,
    e2AtSL γ z, e2ScaleCorrection γ c hc z, levelThreeEisensteinTwo]
  rw [show denom γ z ^ (-(2 : ℤ)) = (denom γ z ^ (2 : ℕ))⁻¹ by simp]
  field_simp [denom_ne_zero γ z]
  ring

private theorem scaleThreeS (z : ℍ) : scaleThree (S • z) = S • divideThree z := by
  rw [UpperHalfPlane.ext_iff, modular_S_smul, modular_S_smul, coe_scaleThree]
  change 3 * (-(z : ℂ))⁻¹ = (-(↑(divideThree z) : ℂ))⁻¹
  simp [mul_comm, mul_inv_rev]

theorem levelThreeEisensteinTwoSlashS : (levelThreeEisensteinTwo ∣[(2 : ℤ)] S) =
    fun z : ℍ => (1 / 6 : ℂ) * E2 (divideThree z) + (-1 / 2 : ℂ) * E2 z := by
  ext z : 1
  rw [SL_slash_apply, levelThreeEisensteinTwo, scaleThreeS, e2AtSL S (divideThree z), e2AtSL S z]
  rw [ModularGroup.denom_S z, ModularGroup.denom_S (divideThree z)]
  simp only [D2_S, coe_divideThree]
  rw [show (z : ℂ) ^ (-(2 : ℤ)) = ((z : ℂ) ^ (2 : ℕ))⁻¹ by simp]
  field_simp [z.ne_zero]
  ring

private theorem tendstoScaledIm {a : ℝ} (ha : 0 < a) {s : ℍ → ℍ}
    (hs : ∀ z, (s z).im = a * z.im) : Tendsto s atImInfty atImInfty := by
  simp only [atImInfty, tendsto_comap_iff, Function.comp_def, hs]
  exact tendsto_comap.const_mul_atTop ha

private theorem e2ScaledBounded (s : ℍ → ℍ) (hs : Tendsto s atImInfty atImInfty) (a b : ℂ) :
    IsBoundedAtImInfty (fun z : ℍ => a * E2 (s z) + b * E2 z) := by
  have h : Asymptotics.IsBigO atImInfty E2 (1 : ℍ → ℝ) := isBoundedAtImInfty_E2
  exact ((h.comp_tendsto hs).const_mul_left a).add (h.const_mul_left b)

private theorem levelThreeEisensteinTwoHolo : MDiff levelThreeEisensteinTwo := by
  have hE := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have hMaps : Set.MapsTo (fun z : ℂ => 3 * z) upperHalfPlaneSet upperHalfPlaneSet :=
    fun z hz => (scaleThree ⟨z, hz⟩).2
  have hDiff : DifferentiableOn ℂ (fun z : ℂ => 3 * z) upperHalfPlaneSet := by fun_prop
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine ((((hE.comp hDiff hMaps).const_mul 3).sub hE).div_const 2).congr fun z hz => ?_
  have hz' := hMaps hz
  simp [levelThreeEisensteinTwo, Function.comp_def, ofComplex_apply_of_im_pos hz,
    ofComplex_apply_of_im_pos hz']
  rfl

theorem levelThreeEisensteinTwoHasChar : HasChar 2 (1 : DirichletCharacter ℂ 3) levelThreeEisensteinTwo := by
  intro γ hγ
  have hu : IsUnit (γ 1 1 : ZMod 3) := (Group.isUnit (⟨γ, hγ⟩ : Gamma0 3)).map (Gamma0Map 3)
  rw [MulChar.one_apply hu, one_smul]
  exact levelThreeEisensteinTwoInvariant γ hγ

def levelThreeEisensteinTwoModular :
    ModularForm (Gamma1 3 : Subgroup (GL (Fin 2) ℝ)) 2 := by
  refine levelThreeModularOfTwoCusps levelThreeEisensteinTwoHasChar levelThreeEisensteinTwoHolo ?_ ?_
  · rw [show levelThreeEisensteinTwo = fun z : ℍ => (3 / 2 : ℂ) * E2 (scaleThree z) +
        (-1 / 2 : ℂ) * E2 z by funext z; unfold levelThreeEisensteinTwo; ring]
    refine e2ScaledBounded scaleThree (tendstoScaledIm (by norm_num : (0 : ℝ) < 3) ?_) _ _
    intro z
    change (3 * (z : ℂ)).im = 3 * z.im
    simp [Complex.mul_im]
  · change IsBoundedAtImInfty (levelThreeEisensteinTwo ∣[(2 : ℤ)] S)
    rw [levelThreeEisensteinTwoSlashS]
    refine e2ScaledBounded divideThree (tendstoScaledIm (by norm_num : (0 : ℝ) < 3⁻¹) ?_) _ _
    intro z
    change ((3 : ℂ)⁻¹ * (z : ℂ)).im = _
    rw [show (3 : ℂ)⁻¹ = ((3 : ℝ)⁻¹ : ℂ) by norm_num]
    simp [Complex.mul_im]

#print axioms levelThreeEisensteinTwoInvariant
#print axioms levelThreeEisensteinTwoSlashS
#print axioms levelThreeEisensteinTwoModular

end

end K124
