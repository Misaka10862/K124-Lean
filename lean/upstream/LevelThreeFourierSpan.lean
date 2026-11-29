import LevelThreeCuspBound
import FourierCoefficientSpan
import ClassicalProbeCharacters
import Eisenstein125Fourier
import Eisenstein63Fourier

namespace K124

open UpperHalfPlane CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ModularForm

noncomputable section

local notation "Γ₁₃" => (Gamma1 3 : Subgroup (GL (Fin 2) ℝ))

private def characterCuspSubmodule (k : ℕ) (χ : DirichletCharacter ℂ 3) :
    Submodule ℂ (CuspForm Γ₁₃ (k : ℤ)) where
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

private def levelThreeCoefficientMap {k : ℕ} {χ : DirichletCharacter ℂ 3} :
    characterCuspSubmodule k χ →ₗ[ℂ] (ℕ → ℂ) where
  toFun f i := (qExpansion 1 f.val).coeff i
  map_add' f g := by
    funext i
    change (qExpansion 1 ((f.val : ℍ → ℂ) + (g.val : ℍ → ℂ))).coeff i =
      (qExpansion 1 f.val).coeff i + (qExpansion 1 g.val).coeff i
    rw [ModularForm.qExpansion_add one_pos one_mem_levelThreePeriods f.val g.val, map_add]
  map_smul' c f := by
    funext i
    change (qExpansion 1 (c • (f.val : ℍ → ℂ))).coeff i = c • (qExpansion 1 f.val).coeff i
    rw [ModularForm.qExpansion_smul one_pos one_mem_levelThreePeriods c f.val,
      PowerSeries.coeff_smul]

private theorem oddLevelThreeCharacterUnique {χ ψ : DirichletCharacter ℂ 3}
    (hχ : χ.Odd) (hψ : ψ.Odd) : χ = ψ := by
  apply MulChar.ext'
  intro z
  rcases (by decide : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = -1) z with rfl | rfl | rfl
  · rw [χ.map_zero, ψ.map_zero]
  · simp
  · exact hχ.trans hψ.symm

/-- Each column of the finite table is the initial Fourier series of an
actual cusp form of level three with odd nebentypus. -/
def RealizesLevelThreeFourierTable {d : ℕ} (k N : ℕ) (basis : ℕ → Fin d → ℤ) : Prop :=
  ∃ (χ : DirichletCharacter ℂ 3) (forms : Fin d → CuspForm Γ₁₃ (k : ℤ)),
    χ.Odd ∧ (∀ j, HasChar k χ (forms j)) ∧
      ∀ n ≤ N, ∀ j, (qExpansion 1 (forms j)).coeff n = (basis n j : ℂ)

/-- A realized triangular table spans the initial expansion of every
odd-weight newform of level three, using the proved cusp bound. -/
theorem levelThreeNewformFourierSpanOfRealizedTable {d k N : ℕ}
    (hk : Odd k) (hb : 8 * k / 12 < 2 * (d + 2)) (hN : d ≤ N)
    {basis : ℕ → Fin d → ℤ} (hDet : (firstFourierRows basis).det = 1)
    (hTable : RealizesLevelThreeFourierTable k N basis) (f : Newform k) (hM : f.M = 3) :
    ∃ v : Fin d → ℂ, ∀ n ≤ N, f.a n = evaluateFourier basis v n := by
  have hfOdd := oddNewformNebentypus f hk
  rcases f with ⟨M, _, form, χf, hchar, _, _, _⟩
  change M = 3 at hM
  subst M
  obtain ⟨χ, forms, hχ, hforms, hCoeff⟩ := hTable
  have hEq : χf = χ := oddLevelThreeCharacterUnique hfOdd hχ
  subst χf
  let f : characterCuspSubmodule k χ := ⟨form, hchar⟩
  let g (j : Fin d) : characterCuspSubmodule k χ := ⟨forms j, hforms j⟩
  have hinj : Function.Injective fun x : characterCuspSubmodule k χ =>
      fun i : Fin d => levelThreeCoefficientMap x (i.val + 1) := by
    intro x y hxy
    apply Subtype.ext
    exact levelThreeCuspEqOfInitialCoefficients x.property y.property hb (fun i => congrFun hxy i)
  exact fourierSpanOfInitialCoefficientInjectivity hN levelThreeCoefficientMap f g basis
    hinj hDet hCoeff

theorem eisenstein125FourierSpanOfRealizedTable
    (hTable : RealizesLevelThreeFourierTable 125 (5 * 40) Eisenstein125Fourier.basis)
    (f : Newform 125) (hM : f.M = 3) :
    ∃ v : Fin 40 → ℂ, ∀ n ≤ 5 * 40, f.a n = evaluateFourier Eisenstein125Fourier.basis v n :=
  levelThreeNewformFourierSpanOfRealizedTable (by decide) (by decide) (by decide)
    Eisenstein125Fourier.determinantOne hTable f hM

theorem eisenstein63FourierSpanOfRealizedTable
    (hTable : RealizesLevelThreeFourierTable 63 (5 * 20) Eisenstein63Fourier.basis)
    (f : Newform 63) (hM : f.M = 3) :
    ∃ v : Fin 20 → ℂ, ∀ n ≤ 5 * 20, f.a n = evaluateFourier Eisenstein63Fourier.basis v n :=
  levelThreeNewformFourierSpanOfRealizedTable (by decide) (by decide) (by decide)
    Eisenstein63Fourier.determinantOne hTable f hM

/-- A length-d family with initial orders `1, …, d` spans the actual
level-three cusp space whenever the proved coefficient bound applies. -/
theorem levelThreeCuspSpanOfOrders {k d : ℕ} {χ : DirichletCharacter ℂ 3}
    (hb : 8 * k / 12 < 2 * (d + 2)) {f : CuspForm Γ₁₃ (k : ℤ)} (hf : HasChar k χ f)
    (forms : Fin d → CuspForm Γ₁₃ (k : ℤ)) (hforms : ∀ j, HasChar k χ (forms j))
    (hOrders : ∀ j, (qExpansion 1 (forms j)).order = (↑(j.val + 1) : ℕ∞)) :
    ∃ x : Fin d → ℂ, f = ∑ j, x j • forms j := by
  let f' : characterCuspSubmodule k χ := ⟨f, hf⟩
  let B (j : Fin d) : characterCuspSubmodule k χ := ⟨forms j, hforms j⟩
  let A : Matrix (Fin d) (Fin d) ℂ := fun i j => levelThreeCoefficientMap (B j) (i.val + 1)
  have hTri : A.IsLowerTriangular := by
    intro i j hij
    change (qExpansion 1 (forms j)).coeff (i.val + 1) = 0
    apply PowerSeries.coeff_of_lt_order
    rw [hOrders j]
    exact ENat.natCast_lt_natCast.mpr (Nat.succ_lt_succ hij)
  have hUnit : IsUnit A := by
    apply (Matrix.isUnit_iff_isUnit_det A).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_of_isLowerTriangular A hTri]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact ((PowerSeries.order_eq_nat).mp (hOrders j)).1
  obtain ⟨U, hU⟩ := hUnit
  let y : Fin d → ℂ := fun i => levelThreeCoefficientMap f' (i.val + 1)
  let x : Fin d → ℂ := (U⁻¹).val.mulVec y
  have hSolve : A.mulVec x = y := by
    dsimp only [x]
    rw [← hU, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  let g : characterCuspSubmodule k χ := ∑ j : Fin d, x j • B j
  have hfg : f' = g := by
    apply Subtype.ext
    apply levelThreeCuspEqOfInitialCoefficients f'.property g.property hb
    intro i
    change y i = levelThreeCoefficientMap g (i.val + 1)
    simpa only [A, g, Matrix.mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hSolve.symm i
  refine ⟨x, ?_⟩
  change (characterCuspSubmodule k χ).subtype f' = _
  rw [hfg]
  simp only [g, map_sum, map_smul, B, Submodule.subtype_apply]

/-- An actual spanning family whose columns are combinations of the
recorded columns transfers every newform to the recorded Fourier table. -/
theorem levelThreeNewformFourierSpanOfSpanningForms {k d N : ℕ}
    (hk : Odd k) {χ : DirichletCharacter ℂ 3} (hχ : χ.Odd)
    (forms : Fin d → CuspForm Γ₁₃ (k : ℤ)) (hforms : ∀ j, HasChar k χ (forms j))
    (hSpan : ∀ g : CuspForm Γ₁₃ (k : ℤ), HasChar k χ g → ∃ x : Fin d → ℂ, g = ∑ j, x j • forms j)
    (basis : ℕ → Fin d → ℤ) (coords : Fin d → Fin d → ℤ)
    (hCoeffs : ∀ j n, n ≤ N → (qExpansion 1 (forms j)).coeff n =
      ∑ i, (basis n i : ℂ) * (coords i j : ℂ)) (f : Newform k) (hM : f.M = 3) :
    ∃ v : Fin d → ℂ, ∀ n ≤ N, f.a n = evaluateFourier basis v n := by
  have hfOdd := oddNewformNebentypus f hk
  rcases f with ⟨M, _, form, χf, hchar, _, _, _⟩
  change M = 3 at hM
  subst M
  have hEq : χf = χ := oddLevelThreeCharacterUnique hfOdd hχ
  subst χf
  obtain ⟨x, hx⟩ := hSpan form hchar
  let f' : characterCuspSubmodule k χ := ⟨form, hchar⟩
  let B (j : Fin d) : characterCuspSubmodule k χ := ⟨forms j, hforms j⟩
  have hf' : f' = ∑ j : Fin d, x j • B j := by
    apply Subtype.ext
    change (characterCuspSubmodule k χ).subtype f' =
      (characterCuspSubmodule k χ).subtype (∑ j : Fin d, x j • B j)
    simpa only [map_sum, map_smul, Submodule.subtype_apply, f', B] using hx
  let y (i : Fin d) : ℂ := ∑ j : Fin d, (coords i j : ℂ) * x j
  refine ⟨y, fun n hn => ?_⟩
  change levelThreeCoefficientMap f' n = evaluateFourier basis y n
  rw [hf']
  have hRow (j : Fin d) : levelThreeCoefficientMap (B j) n =
      ∑ i : Fin d, (basis n i : ℂ) * (coords i j : ℂ) := hCoeffs j n hn
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hRow, evaluateFourier, y]
  calc
    _ = ∑ j : Fin d, ∑ i : Fin d, (basis n i : ℂ) * ((coords i j : ℂ) * x j) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

#print axioms eisenstein125FourierSpanOfRealizedTable
#print axioms eisenstein63FourierSpanOfRealizedTable
#print axioms levelThreeCuspSpanOfOrders
#print axioms levelThreeNewformFourierSpanOfSpanningForms

end

end K124
