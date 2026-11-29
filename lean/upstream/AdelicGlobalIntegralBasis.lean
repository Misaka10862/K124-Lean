import AdelicGlobalLatticeLocalBasis
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module

namespace K124

open Module NumberField IsDedekindDomain HeightOneSpectrum Matrix
open scoped BigOperators Classical nonZeroDivisors

noncomputable section

/-- Over a principal ring of integers, one rational matrix gives bases of all
the completed local lattices of a finite-adelic invertible matrix. -/
theorem finiteAdeleMatrixHasGlobalIntegralBasis (K ι : Type) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] [Fintype ι] [DecidableEq ι]
    (g : (Matrix ι ι (FiniteAdeleRing (𝓞 K) K))ˣ) :
    ∃ B : Matrix ι ι K, IsUnit B ∧ ∀ (v : HeightOneSpectrum (𝓞 K)),
      ∃ P : Matrix ι ι (v.adicCompletionIntegers K), IsUnit P ∧
        (algebraMap K (v.adicCompletion K)).mapMatrix B =
          finiteAdeleMatrixAt K ι v g.val * (v.adicCompletionIntegers K).subtype.mapMatrix P := by
  obtain ⟨Λ, hL, hΛ⟩ := finiteAdeleMatrixIntersectionIsFullLattice K ι g
  letI : Module.Finite (𝓞 K) Λ := Module.Finite.of_fg hL.1
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := 𝓞 K) (M := Λ)
  let β : Fin n → (ι → K) := Λ.subtype ∘ b
  have hIndInt : LinearIndependent (𝓞 K) β :=
    b.linearIndependent.map' Λ.subtype (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hInd : LinearIndependent K β := hIndInt.localization K (𝓞 K)⁰
  have hSpanInt : Submodule.span (𝓞 K) (Set.range β) = Λ := by
    change Submodule.span (𝓞 K) (Set.range (Λ.subtype ∘ b)) = Λ
    rw [Set.range_comp, ← LinearMap.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hSpan : Submodule.span K (Set.range β) = ⊤ := by
    apply top_unique
    rw [← hL.2, Submodule.span_le, ← hSpanInt]
    exact Submodule.span_subset_span (𝓞 K) K _
  let bK : Basis (Fin n) K (ι → K) := Basis.mk hInd (le_of_eq hSpan.symm)
  have hCard : Fintype.card (Fin n) = Fintype.card ι :=
    (Module.finrank_eq_card_basis bK).symm.trans (Module.finrank_eq_card_basis (Pi.basisFun K ι))
  let k := Fintype.equivOfCardEq hCard
  let c := b.reindex k
  let B : Matrix ι ι K := Matrix.of fun i j => (c j).val i
  have hB : IsUnit B := by
    apply Matrix.linearIndependent_cols_iff_isUnit.mp
    have hCol : B.col = β ∘ k.symm := by
      funext j
      change ((b.reindex k) j).val = (b (k.symm j)).val
      rw [Basis.reindex_apply]
    rw [hCol]
    exact hInd.comp k.symm k.symm.injective
  refine ⟨B, hB, ?_⟩
  intro v
  obtain ⟨C, _, hC, Q, hQ, hMatch⟩ := finiteAdeleGlobalLatticeHasLocalBasis K ι g v
  let L := v.adicCompletion K
  let S := v.adicCompletionIntegers K
  let ρ := S.subtype
  let e := algebraMap K L
  let G := finiteAdeleMatrixAt K ι v g.val
  have hG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1
    (g.isUnit.map (finiteAdeleMatrixAt K ι v))
  let D : Matrix ι ι S := Matrix.of fun i j =>
    ⟨(G⁻¹ * e.mapMatrix B) i j, (hΛ (c j).val).1 (c j).property v i⟩
  have hD : ρ.mapMatrix D = G⁻¹ * e.mapMatrix B := rfl
  let x (j : ι) : Λ := ⟨fun i => C i j, (hΛ _).2 (hC j)⟩
  let E : Matrix ι ι S := Matrix.of fun i j => algebraMap (𝓞 K) S (c.repr (x j) i)
  have hExpand : e.mapMatrix B * ρ.mapMatrix E = e.mapMatrix C := by
    ext i j : 1
    have h := congrArg Λ.subtype (c.sum_repr (x j))
    rw [map_sum] at h
    simp only [map_smul] at h
    have hCoord := congrFun h i
    simp only [Finset.sum_apply, Pi.smul_apply, Algebra.smul_def] at hCoord
    change (∑ a, algebraMap (𝓞 K) K (c.repr (x j) a) * (c a).val i) = C i j at hCoord
    calc
      _ = e (∑ a, algebraMap (𝓞 K) K (c.repr (x j) a) * (c a).val i) := by
        rw [Matrix.mul_apply, map_sum]
        apply Finset.sum_congr rfl
        intro a _
        change e ((c a).val i) * algebraMap (𝓞 K) L (c.repr (x j) a) = _
        rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) K L]
        exact mul_comm _ _
      _ = _ := by rw [hCoord] <;> rfl
  have hDE : D * E = Q := by
    have hMap : ρ.mapMatrix (D * E) = ρ.mapMatrix Q := by
      have hMatch' : e.mapMatrix C = G * ρ.mapMatrix Q := hMatch
      rw [map_mul, hD, mul_assoc, hExpand, hMatch', ← mul_assoc,
        Matrix.nonsing_inv_mul G hG, Matrix.one_mul]
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun A : Matrix ι ι L => A i j) hMap)
  have hDU : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).2 (by
    have h := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
    rw [← hDE, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h)
  refine ⟨D, hDU, ?_⟩
  change e.mapMatrix B = G * ρ.mapMatrix D
  rw [hD, Matrix.mul_nonsing_inv_cancel_left G (e.mapMatrix B) hG]

#print axioms finiteAdeleMatrixHasGlobalIntegralBasis

end
end K124
