import LevelThreeEtaTransform
import LevelThreeGenerators
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.Newform

namespace K124

open UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups Manifold ModularForm

set_option maxHeartbeats 1800000

noncomputable section

def levelThreeOddCharacter : DirichletCharacter ℂ 3 where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have hCases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 := by decide
    have hn0 : (-1 : ZMod 3) ≠ 0 := by decide
    have hn1 : (-1 : ZMod 3) ≠ 1 := by decide
    rcases hCases x with rfl | rfl | rfl <;>
      rcases hCases y with rfl | rfl | rfl <;> simp [hn0, hn1]
  map_nonunit' x hx := by
    have he : x = 0 := by
      by_contra hn
      exact hx (isUnit_iff_ne_zero.mpr hn)
    simp [he]

theorem levelThreeOddCharacter_odd : levelThreeOddCharacter.Odd := by
  have hn0 : (-1 : ZMod 3) ≠ 0 := by decide
  have hn1 : (-1 : ZMod 3) ≠ 1 := by decide
  change (if (-1 : ZMod 3) = 0 then 0 else if (-1 : ZMod 3) = 1 then 1 else -1) = (-1 : ℂ)
  simp [hn0, hn1]

private theorem lowerParabolicMatrix : (levelThreeLowerParabolic : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1, 0; 3, 1] := by decide

private theorem lowerParabolicDenom (z : ℍ) : denom levelThreeLowerParabolic z = 3 * (z : ℂ) + 1 := by
  simp [ModularGroup.denom_apply, lowerParabolicMatrix]

private theorem lowerParabolicAction (z : ℍ) :
    ((levelThreeLowerParabolic • z : ℍ) : ℂ) = (z : ℂ) / (3 * (z : ℂ) + 1) := by
  rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos (by simp), lowerParabolicDenom]
  simp [UpperHalfPlane.num, lowerParabolicMatrix]

/-- A transformation law on the three generators implies the character law
on the whole level-three group. -/
theorem levelThreeHasCharOfGenerators {k : ℕ} {χ : DirichletCharacter ℂ 3} {f : ℍ → ℂ}
    (hT : f ∣[(k : ℤ)] T = f) (hU : f ∣[(k : ℤ)] levelThreeLowerParabolic = f)
    (hNeg : f ∣[(k : ℤ)] (-1 : SL(2, ℤ)) = χ (-1) • f) : HasChar k χ f := by
  let a : Gamma0 3 →* ℂ := χ.toMonoidHom.comp (Gamma0Map 3)
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {γ | ∃ h : γ ∈ Gamma0 3, f ∣[(k : ℤ)] γ = a ⟨γ, h⟩ • f}
      one_mem' := ⟨one_mem _, by
        change f ∣[(k : ℤ)] (1 : SL(2, ℤ)) = a 1 • f
        simp⟩
      mul_mem' := by
        rintro γ δ ⟨hγ, hfγ⟩ ⟨hδ, hfδ⟩
        refine ⟨mul_mem hγ hδ, ?_⟩
        change f ∣[(k : ℤ)] (γ * δ) = a ((⟨γ, hγ⟩ : Gamma0 3) * ⟨δ, hδ⟩) • f
        rw [SlashAction.slash_mul, hfγ, ModularForm.SL_smul_slash, hfδ, smul_smul, map_mul]
      inv_mem' := by
        rintro γ ⟨hγ, hfγ⟩
        refine ⟨inv_mem hγ, ?_⟩
        let δ : Gamma0 3 := ⟨γ, hγ⟩
        have hab : a δ⁻¹ * a δ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        change f ∣[(k : ℤ)] γ⁻¹ = a δ⁻¹ • f
        calc
          _ = a δ⁻¹ • (a δ • (f ∣[(k : ℤ)] γ⁻¹)) := by rw [smul_smul, hab, one_smul]
          _ = a δ⁻¹ • ((a δ • f) ∣[(k : ℤ)] γ⁻¹) := by rw [ModularForm.SL_smul_slash]
          _ = _ := by rw [show a δ • f = f ∣[(k : ℤ)] γ from hfγ.symm,
                        ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have hH : Gamma0 3 ≤ H := by
    rw [levelThreeGenerators, Subgroup.closure_le]
    intro γ hγ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
    rcases hγ with rfl | rfl | rfl
    · refine ⟨by rw [Gamma0_mem]; decide, ?_⟩
      change f ∣[(k : ℤ)] T = χ (T 1 1 : ZMod 3) • f
      simpa [ModularGroup.coe_T] using hT
    · refine ⟨by rw [Gamma0_mem]; decide, ?_⟩
      change f ∣[(k : ℤ)] levelThreeLowerParabolic = χ (levelThreeLowerParabolic 1 1 : ZMod 3) • f
      simpa [lowerParabolicMatrix] using hU
    · refine ⟨by rw [Gamma0_mem]; decide, ?_⟩
      change f ∣[(k : ℤ)] (-1 : SL(2, ℤ)) = χ ((-1 : SL(2, ℤ)) 1 1 : ZMod 3) • f
      simpa using hNeg
  intro γ hγ
  obtain ⟨_, he⟩ := hH hγ
  exact he

private theorem levelThreeWeightThreeNeg (f : ℍ → ℂ) :
    f ∣[(3 : ℤ)] (-1 : SL(2, ℤ)) = levelThreeOddCharacter (-1) • f := by
  ext z : 1
  rw [SL_slash_apply, SL_neg_smul, one_smul]
  rw [show levelThreeOddCharacter (-1) = -1 from levelThreeOddCharacter_odd]
  rw [ModularGroup.denom_apply]
  norm_num [smul_eq_mul, zpow_neg]

theorem levelThreeEta0HasChar : HasChar 3 levelThreeOddCharacter levelThreeEta0 := by
  refine levelThreeHasCharOfGenerators ?_ ?_ (levelThreeWeightThreeNeg _)
  · ext z : 1
    have hd : denom T z = 1 := by simp [ModularGroup.denom_apply, ModularGroup.coe_T]
    rw [SL_slash_apply, hd, one_zpow, mul_one, modular_T_smul]
    simpa only [levelThreeEta0, coe_scaleThree, coe_vadd, Complex.ofReal_one, add_comm] using
      levelThreeEta0Translate z
  · ext z : 1
    rw [slash_action_eq'_iff]
    simp only [levelThreeEta0, coe_scaleThree]
    rw [lowerParabolicAction]
    simpa [lowerParabolicMatrix, levelThreeEta0] using levelThreeEta0Lower z

theorem levelThreeEta1HasChar : HasChar 3 levelThreeOddCharacter levelThreeEta1 := by
  refine levelThreeHasCharOfGenerators ?_ ?_ (levelThreeWeightThreeNeg _)
  · ext z : 1
    have hd : denom T z = 1 := by simp [ModularGroup.denom_apply, ModularGroup.coe_T]
    rw [SL_slash_apply, hd, one_zpow, mul_one, modular_T_smul]
    simpa only [levelThreeEta1, coe_scaleThree, coe_vadd, Complex.ofReal_one, add_comm] using
      levelThreeEta1Translate z
  · ext z : 1
    rw [slash_action_eq'_iff]
    simp only [levelThreeEta1, coe_scaleThree]
    rw [lowerParabolicAction]
    simpa [lowerParabolicMatrix, levelThreeEta1] using levelThreeEta1Lower z

private theorem etaScaledDifferentiable {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℂ (fun x : ℂ => ModularForm.eta (3 * x)) z := by
  have hz' : 3 * z ∈ upperHalfPlaneSet := (scaleThree ⟨z, hz⟩).2
  exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz').comp z (by fun_prop)

theorem levelThreeEta0Holo : MDiff levelThreeEta0 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z : ℂ => ModularForm.eta z ^ 9 /
    ModularForm.eta (3 * z) ^ 3) (fun z hz => ?_) ?_
  · have hz' : 3 * z ∈ upperHalfPlaneSet := (scaleThree ⟨z, hz⟩).2
    exact (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 9).div
      ((etaScaledDifferentiable hz).pow 3) (pow_ne_zero _ (ModularForm.eta_ne_zero hz'))).differentiableWithinAt
  · intro z hz
    simp [levelThreeEta0, ofComplex_apply_of_im_pos hz]

theorem levelThreeEta1Holo : MDiff levelThreeEta1 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z : ℂ => ModularForm.eta (3 * z) ^ 9 /
    ModularForm.eta z ^ 3) (fun z hz => ?_) ?_
  · exact (((etaScaledDifferentiable hz).pow 9).div
      ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 3)
      (pow_ne_zero _ (ModularForm.eta_ne_zero hz))).differentiableWithinAt
  · intro z hz
    simp [levelThreeEta1, ofComplex_apply_of_im_pos hz]

#print axioms levelThreeEta0HasChar
#print axioms levelThreeEta1HasChar
#print axioms levelThreeEta0Holo
#print axioms levelThreeEta1Holo

end

end K124
