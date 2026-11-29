import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace K124

open ModularForm ModularGroup UpperHalfPlane
open scoped Matrix MatrixGroups ModularForm

noncomputable section

/-- The eta function to the twenty-fourth power obeys the ordinary
weight-twelve transformation law under every integral unimodular matrix. -/
theorem etaPowTwentyFour_smul (γ : SL(2, ℤ)) (z : ℍ) :
    eta (γ • z : ℍ) ^ (24 : ℕ) = eta z ^ (24 : ℕ) * denom γ z ^ (12 : ℤ) := by
  have h := congrFun (SlashInvariantForm.slash_action_generators_SL2Z
    discriminant_S_invariant discriminant_T_invariant γ) z
  simp only [SL_slash_apply, ModularForm.discriminant] at h
  calc
    _ = (eta (γ • z : ℍ) ^ (24 : ℕ) * denom γ z ^ (-(12 : ℤ))) *
        denom γ z ^ (12 : ℤ) := by
      rw [mul_assoc, ← zpow_add₀ (denom_ne_zero γ z), neg_add_cancel, zpow_zero, mul_one]
    _ = _ := by rw [h]

/-- The upper triangular part of a scaled cusp factorization acts by an
affine map of positive slope on the upper half-plane. -/
def etaCuspAffine (g x h : ℤ) (hg : 0 < g) (hh : 0 < h) (z : ℍ) : ℍ :=
  ⟨((g : ℝ) / (h : ℝ) : ℝ) * (z : ℂ) + ((x : ℝ) / (h : ℝ) : ℝ), by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    exact mul_pos (div_pos (by exact_mod_cast hg) (by exact_mod_cast hh)) z.2⟩

theorem coe_etaCuspAffine {g x h : ℤ} (hg : 0 < g) (hh : 0 < h) (z : ℍ) :
    (etaCuspAffine g x h hg hh z : ℂ) = ((g : ℂ) * z + (x : ℂ)) / (h : ℂ) := by
  change (((g : ℝ) / (h : ℝ) : ℝ) : ℂ) * (z : ℂ) +
    (((x : ℝ) / (h : ℝ) : ℝ) : ℂ) = _
  push_cast
  ring

private def slRow (A : SL(2, ℤ)) (i : Fin 2) (z : ℍ) : ℂ :=
  (A i 0 : ℂ) * z + (A i 1 : ℂ)

private theorem denom_eq_slRow (A : SL(2, ℤ)) (z : ℍ) : denom A z = slRow A 1 z :=
  ModularGroup.denom_apply A z

private theorem coe_slSmul (A : SL(2, ℤ)) (z : ℍ) :
    ((A • z : ℍ) : ℂ) = slRow A 0 z / slRow A 1 z := by
  rw [ModularGroup.sl_moeb, coe_smul_of_det_pos (by simp), denom_eq_slRow]
  rfl

private theorem triangularRow (a b g x h z : ℂ) (hh : h ≠ 0) :
    a * ((g * z + x) / h) + b = ((a * g) * z + (a * x + b * h)) / h := by
  field_simp [hh] <;> ring

/-- The integer factorization of a dilated cusp representative gives the
exact nonzero constant needed in the twenty-fourth power of its eta term. -/
theorem etaPowTwentyFourOfCuspFactor (α β : SL(2, ℤ)) {δ g x h : ℤ}
    (hg : 0 < g) (hh : 0 < h)
    (hmat : (!![δ, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) *
      (α : Matrix (Fin 2) (Fin 2) ℤ) =
      (β : Matrix (Fin 2) (Fin 2) ℤ) * !![g, x; 0, h]) (z : ℍ) :
    eta ((δ : ℂ) * ((α • z : ℍ) : ℂ)) ^ (24 : ℕ) =
      eta (etaCuspAffine g x h hg hh z) ^ (24 : ℕ) *
        (denom α z ^ (12 : ℤ) * (h : ℂ) ^ (-(12 : ℤ))) := by
  let u := etaCuspAffine g x h hg hh z
  have hh₀ : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have e₀ : (δ * α 0 0 : ℤ) = β 0 0 * g := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hmat
  have e₁ : (δ * α 0 1 : ℤ) = β 0 0 * x + β 0 1 * h := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hmat
  have e₂ : (α 1 0 : ℤ) = β 1 0 * g := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) hmat
  have e₃ : (α 1 1 : ℤ) = β 1 0 * x + β 1 1 * h := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hmat
  have c₀ : (δ : ℂ) * (α 0 0 : ℂ) = (β 0 0 : ℂ) * (g : ℂ) := by exact_mod_cast e₀
  have c₁ : (δ : ℂ) * (α 0 1 : ℂ) = (β 0 0 : ℂ) * (x : ℂ) + (β 0 1 : ℂ) * (h : ℂ) := by
    exact_mod_cast e₁
  have c₂ : (α 1 0 : ℂ) = (β 1 0 : ℂ) * (g : ℂ) := by exact_mod_cast e₂
  have c₃ : (α 1 1 : ℂ) = (β 1 0 : ℂ) * (x : ℂ) + (β 1 1 : ℂ) * (h : ℂ) := by
    exact_mod_cast e₃
  have hnum : slRow β 0 u = (δ : ℂ) * slRow α 0 z / (h : ℂ) := by
    simp only [slRow, u, coe_etaCuspAffine]
    rw [triangularRow _ _ _ _ _ _ hh₀, ← c₀, ← c₁]
    ring
  have hden : slRow β 1 u = slRow α 1 z / (h : ℂ) := by
    simp only [slRow, u, coe_etaCuspAffine]
    rw [triangularRow _ _ _ _ _ _ hh₀, ← c₂, ← c₃]
  have hden₀ : slRow α 1 z ≠ 0 := denom_eq_slRow α z ▸ denom_ne_zero α z
  have hact : ((β • u : ℍ) : ℂ) = (δ : ℂ) * ((α • z : ℍ) : ℂ) := by
    rw [coe_slSmul β u, coe_slSmul α z, hnum, hden]
    field_simp [hh₀, hden₀] <;> ring
  rw [← hact, etaPowTwentyFour_smul, denom_eq_slRow β u, hden, div_zpow,
    ← denom_eq_slRow α z, zpow_neg, div_eq_mul_inv]

#print axioms etaPowTwentyFour_smul
#print axioms etaPowTwentyFourOfCuspFactor

end

end K124
