import GaussianClassicalAtThree
import GaussianCuspBounds
import GaussianEtaFourierRows
import FourierCoefficientSpan

namespace K124

open UpperHalfPlane CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ModularForm

noncomputable section

private def characterCuspForms {N : ℕ} [NeZero N] (k : ℕ) (χ : DirichletCharacter ℂ N) :
    Submodule ℂ (CuspForm (Gamma1 N) (k : ℤ)) where
  carrier := {f | HasChar k χ f}
  zero_mem' := by
    change HasChar k χ (0 : ℍ → ℂ)
    intro γ _
    simp
  add_mem' {f g} hf hg := by
    change HasChar k χ f at hf
    change HasChar k χ g at hg
    change HasChar k χ ((f : ℍ → ℂ) + (g : ℍ → ℂ))
    intro γ hγ
    rw [SlashAction.add_slash, hf γ hγ, hg γ hγ, smul_add]
  smul_mem' c f hf := by
    change HasChar k χ f at hf
    change HasChar k χ (c • (f : ℍ → ℂ))
    intro γ hγ
    rw [ModularForm.SL_smul_slash, hf γ hγ, smul_comm c]

private def characterCuspCoefficients {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} :
    characterCuspForms k χ →ₗ[ℂ] (ℕ → ℂ) where
  toFun f i := (qExpansion 1 f.val).coeff i
  map_add' f g := by
    funext i
    change (qExpansion 1 ((f.val : ℍ → ℂ) + (g.val : ℍ → ℂ))).coeff i =
      (qExpansion 1 f.val).coeff i + (qExpansion 1 g.val).coeff i
    rw [ModularForm.qExpansion_add one_pos (one_mem_Gamma1_periods N) f.val g.val, map_add]
  map_smul' c f := by
    funext i
    change (qExpansion 1 (c • (f.val : ℍ → ℂ))).coeff i = c • (qExpansion 1 f.val).coeff i
    rw [ModularForm.qExpansion_smul one_pos (one_mem_Gamma1_periods N) c f.val, PowerSeries.coeff_smul]

theorem characterCuspFourierSpanOfActualBasis {N k d precision : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hBound : d ≤ precision)
    (basis : ℕ → Fin d → ℤ) (hDet : (firstFourierRows basis).det = 1)
    (forms : Fin d → {f : CuspForm (Gamma1 N) (k : ℤ) // HasChar k χ f})
    (hCoeff : ∀ n ≤ precision, ∀ j, (qExpansion 1 (forms j).val).coeff n = (basis n j : ℂ))
    (hZero : ∀ f : CuspForm (Gamma1 N) (k : ℤ), HasChar k χ f →
      (∀ j < d + 1, (qExpansion 1 f).coeff j = 0) → f = 0) :
    CuspSpaceFourierSpanAt (k := k) χ precision basis := by
  let a : characterCuspForms k χ →ₗ[ℂ] (ℕ → ℂ) := characterCuspCoefficients
  have hInj : Function.Injective fun f (i : Fin d) => a f (i.val + 1) := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply Subtype.ext
    refine hZero (x - y).val (x - y).property fun n hn => ?_
    by_cases hn₀ : n = 0
    · subst n
      exact CuspFormClass.qExpansion_coeff_zero (x - y).val one_pos (one_mem_Gamma1_periods N)
    · let i : Fin d := ⟨n - 1, by omega⟩
      have hIndex : i.val + 1 = n := by dsimp [i]; omega
      have he : a x n = a y n := by simpa only [hIndex] using congrFun hxy i
      change a (x - y) n = 0
      rw [map_sub, Pi.sub_apply, he, sub_self]
  intro f hf
  let g : characterCuspForms k χ := ⟨f, hf⟩
  let G (i : Fin d) : characterCuspForms k χ := ⟨(forms i).val, (forms i).property⟩
  exact fourierSpanOfInitialCoefficientInjectivity hBound a g G basis hInj hDet hCoeff

theorem gaussianClassicalFourierSpans62 : GaussianClassicalFourierSpans62 :=
  ⟨characterCuspFourierSpanOfActualBasis (by decide)
      GaussianC4Fourier.basis GaussianC4Fourier.determinantOne gaussianC4EtaForm
      gaussianC4EtaFourierRows gaussianC4EqZeroOfVanishing,
    characterCuspFourierSpanOfActualBasis (by decide)
      GaussianC8Fourier.basis GaussianC8Fourier.determinantOne gaussianC8EtaForm
      gaussianC8EtaFourierRows gaussianC8EqZeroOfVanishing,
    characterCuspFourierSpanOfActualBasis (by decide)
      GaussianJplusFourier.basis GaussianJplusFourier.determinantOne gaussianJplusEtaForm
      gaussianJplusEtaFourierRows gaussianJplusEqZeroOfVanishing⟩

#print axioms gaussianClassicalFourierSpans62

end

end K124
