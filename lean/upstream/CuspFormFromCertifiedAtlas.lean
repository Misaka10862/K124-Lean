import EtaCuspQProfile
import GaussianCharacterOfParabolics
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.Group

namespace K124

open UpperHalfPlane ModularForm CongruenceSubgroup ModularGroup
  Matrix.SpecialLinearGroup UpperTheory.V.Af OnePoint
open scoped BigOperators MatrixGroups ModularForm Manifold

noncomputable section

/-- The product of finitely many dilated eta functions with integral
exponents is holomorphic on the upper half-plane. -/
theorem dilatedEtaProductHolomorphic {ι : Type*} [Fintype ι]
    (δ r : ι → ℤ) (hδ : ∀ i, 0 < δ i) : MDiff (dilatedEtaProduct δ r) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z : ℂ => ∏ i, eta ((δ i : ℂ) * z) ^ r i) ?_ ?_
  · have hterm (i : ι) : DifferentiableOn ℂ (fun z : ℂ => eta ((δ i : ℂ) * z) ^ r i) upperHalfPlaneSet := by
      intro z hz
      have hpos : (δ i : ℂ) * z ∈ upperHalfPlaneSet := by
        let u : ℍ := etaCuspAffine (δ i) 0 1 (hδ i) (by decide) ⟨z, hz⟩
        simpa [u, coe_etaCuspAffine] using u.2
      have h : DifferentiableAt ℂ (fun z : ℂ => eta ((δ i : ℂ) * z)) z :=
        (differentiableAt_eta_of_mem_upperHalfPlaneSet hpos).comp z
          (by fun_prop)
      exact (h.zpow (Or.inl (eta_ne_zero hpos))).differentiableWithinAt
    classical
    generalize (Finset.univ : Finset ι) = s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiableOn_const (1 : ℂ)
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (hterm i).mul ih
  · intro z hz
    simp [dilatedEtaProduct, ofComplex_apply_of_im_pos hz]

/-- Build an actual cusp form from its character law, holomorphy, and
vanishing at every representative of the rational cusps. -/
def cuspFormOfCertifiedAtlas {N k m : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {f : ℍ → ℂ} (A : Fin m → SL(2, ℤ))
    (hCover : ∀ γ : SL(2, ℤ), ∃ i : Fin m, ∃ n : ℤ, γ * (A i * T ^ n)⁻¹ ∈ Gamma0 N)
    (hχ : HasChar k χ f) (hHol : MDiff f)
    (hZero : ∀ i, IsZeroAtImInfty (f ∣[(k : ℤ)] A i)) :
    CuspForm (Gamma1 N) (k : ℤ) where
  toFun := f
  slash_action_eq' g hg := by
    rcases hg with ⟨γ, hγ, rfl⟩
    obtain ⟨_, h11, h10⟩ := (Gamma1_mem N γ).mp hγ
    change f ∣[(k : ℤ)] γ = f
    rw [hχ γ (Gamma0_mem.mpr h10), h11, map_one, one_smul]
  holo' := hHol
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    obtain ⟨i, n, h0⟩ := hCover γ
    let τ := A i * T ^ n
    let d := γ * τ⁻¹
    have hd : d ∈ Gamma0 N := h0
    have hγ : γ = d * τ := by change γ = (γ * τ⁻¹) * τ; group
    have hT : (((T ^ n : SL(2, ℤ)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
      change ((((T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) = 0
      simp [ModularGroup.coe_T_zpow]
    rw [hγ, SlashAction.slash_mul, hχ d hd, ModularForm.SL_smul_slash]
    have hτ : IsZeroAtImInfty (f ∣[(k : ℤ)] τ) := by
      change IsZeroAtImInfty (f ∣[(k : ℤ)] (A i * T ^ n))
      rw [SlashAction.slash_mul, SL_slash]
      exact IsZeroAtImInfty.slash (k : ℤ) hT (hZero i)
    exact (zeroAtImInftySubmodule ℂ).smul_mem _ hτ

@[simp] theorem coeCuspFormOfCertifiedAtlas {N k m : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {f : ℍ → ℂ} (A : Fin m → SL(2, ℤ))
    (hCover : ∀ γ : SL(2, ℤ), ∃ i : Fin m, ∃ n : ℤ, γ * (A i * T ^ n)⁻¹ ∈ Gamma0 N)
    (hχ : HasChar k χ f) (hHol : MDiff f)
    (hZero : ∀ i, IsZeroAtImInfty (f ∣[(k : ℤ)] A i)) :
    (cuspFormOfCertifiedAtlas A hCover hχ hHol hZero : ℍ → ℂ) = f := rfl

/-- Compose the right-coset cover with the certified translation
orbits of the cusps. -/
theorem atlasCoverOfRightCosets {N m d : ℕ}
    (R : Fin d → SL(2, ℤ)) (A : Fin m → SL(2, ℤ))
    (hR : ∀ γ : SL(2, ℤ), ∃ i : Fin d, γ * (R i)⁻¹ ∈ Gamma0 N)
    (hA : ∀ i : Fin d, ∃ j : Fin m, ∃ b : ℤ, R i * (A j * T ^ b)⁻¹ ∈ Gamma0 N) :
    ∀ γ : SL(2, ℤ), ∃ j : Fin m, ∃ b : ℤ, γ * (A j * T ^ b)⁻¹ ∈ Gamma0 N := by
  intro γ
  obtain ⟨i, hi⟩ := hR γ
  obtain ⟨j, b, hj⟩ := hA i
  refine ⟨j, b, ?_⟩
  convert (Gamma0 N).mul_mem hi hj using 1
  group

#print axioms dilatedEtaProductHolomorphic
#print axioms cuspFormOfCertifiedAtlas
#print axioms atlasCoverOfRightCosets

end

end K124
