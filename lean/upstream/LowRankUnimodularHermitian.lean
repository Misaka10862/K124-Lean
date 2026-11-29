import HermitianIntegerGramChange
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace K124

open Module NumberField InfinitePlace Matrix MeasureTheory
open scoped BigOperators Classical ComplexOrder

noncomputable section

variable (K : Type*) [Field K] [NumberField K] [IsCMField K]

private theorem hermitianIntegerPairing_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (H : Matrix κ κ (𝓞 K)) (x y : κ → 𝓞 K) :
    hermitianIntegerPairing K (H.submatrix e e) (x ∘ e) (y ∘ e) =
      hermitianIntegerPairing K H x y := by
  let c := IsCMField.ringOfIntegersComplexConj K
  change (∑ i : ι, c (x (e i)) * (∑ j : ι, H (e i) (e j) * y (e j))) =
    ∑ i : κ, c (x i) * (∑ j : κ, H i j * y j)
  calc
    _ = ∑ i : ι, c (x (e i)) * (∑ j : κ, H (e i) j * y j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun a => c (x (e i)) * a) (Equiv.sum_comp e (fun j => H (e i) j * y j))
    _ = _ := Equiv.sum_comp e (fun i => c (x i) * (∑ j : κ, H i j * y j))

/-- A positive unimodular integral Hermitian form of rank at most three
over an imaginary quadratic PID of planar covolume at most one is equivalent
over its integer ring to the standard form. -/
theorem quadraticLowRankUnimodularHermitianStandard [IsPrincipalIdealRing (𝓞 K)]
    (hTwo : finrank ℚ K = 2) (w : {v : InfinitePlace K // IsComplex v})
    (hPlane : ZLattice.covolume (complexPlaceIntegerLattice K w) volume ≤ 1)
    (r : ℕ) (hr : r ≤ 3) (H : Matrix (Fin r) (Fin r) (𝓞 K))
    (hPos : ((complexPlaceIntegerHom K w).mapMatrix H).PosDef) (hUnit : IsUnit H.det) :
    ∃ U : Matrix (Fin r) (Fin r) (𝓞 K), IsUnit U ∧
      ((((IsCMField.ringOfIntegersComplexConj K).toRingHom.mapMatrix U)ᵀ * H) * U = 1) := by
  let ρ := complexPlaceIntegerHom K w
  let c := (IsCMField.ringOfIntegersComplexConj K).toRingHom
  induction r with
  | zero => exact ⟨1, isUnit_one, Subsingleton.elim _ _⟩
  | succ n ih =>
    let J := Unit ⊕ Fin n
    let e : J ≃ Fin (n + 1) := Fintype.equivOfCardEq (by simp [J, Nat.add_comm])
    let re := Matrix.reindexAlgEquiv (𝓞 K) (𝓞 K) e
    let H' := re.symm H
    have hH' : H' = H.submatrix e e := rfl
    have hPos' : (ρ.mapMatrix H').PosDef := by
      rw [hH']
      exact hPos.submatrix e.injective
    have hUnit' : IsUnit H'.det := by rwa [hH', Matrix.det_submatrix_equiv_self]
    obtain ⟨b, hOne, hOrth⟩ := quadraticHermitianAdaptedIntegerBasis K hTwo w hPlane n hr H hPos hUnit
    let b' := b.map (LinearEquiv.funCongrLeft (𝓞 K) (𝓞 K) e)
    have hPair (i j : J) : hermitianIntegerPairing K H' (b' i) (b' j) =
        hermitianIntegerPairing K H (b i) (b j) := by
      rw [hH']
      exact hermitianIntegerPairing_reindex K e H (b i) (b j)
    obtain ⟨U, D, hU, hDPos, hDDet, hBlock⟩ :=
      positiveHermitianGramSplitOfBasis K hTwo w H' hPos' hUnit' b'
        ((hPair _ _).trans hOne) (fun j => (hPair _ _).trans (hOrth j))
    obtain ⟨V, hV, hStandard⟩ := ih (by omega) D hDPos (hDDet.symm ▸ isUnit_one)
    let W := Matrix.fromBlocks (1 : Matrix Unit Unit (𝓞 K)) 0 0 V
    have hW : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr (by
      dsimp only [W]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
      exact (Matrix.isUnit_iff_isUnit_det V).mp hV)
    have hAdjW : (c.mapMatrix W)ᵀ =
        Matrix.fromBlocks (1 : Matrix Unit Unit (𝓞 K)) 0 0 (c.mapMatrix V)ᵀ := by
      apply Matrix.ext
      intro i j
      rcases i with i | i <;> rcases j with j | j <;> simp [W, Matrix.fromBlocks]
    have hFinalBlock : (((c.mapMatrix W)ᵀ * Matrix.fromBlocks (1 : Matrix Unit Unit (𝓞 K)) 0 0 D) * W) = 1 := by
      rw [hAdjW]
      dsimp only [W]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      have hStd : (((c.mapMatrix V)ᵀ * D) * V) = 1 := hStandard
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
        zero_add, add_zero, hStd, Matrix.fromBlocks_one]
    have hBlock' : (((c.mapMatrix U)ᵀ * H') * U) =
        Matrix.fromBlocks (1 : Matrix Unit Unit (𝓞 K)) 0 0 D := hBlock
    have hStd' : (((c.mapMatrix (U * W))ᵀ * H') * (U * W)) = 1 := by
      calc
        _ = (((c.mapMatrix W)ᵀ * (((c.mapMatrix U)ᵀ * H') * U)) * W) := by
          simp only [map_mul, Matrix.transpose_mul, mul_assoc]
        _ = 1 := by rw [hBlock', hFinalBlock]
    have hReAdj (A : Matrix J J (𝓞 K)) : re ((c.mapMatrix A)ᵀ) = (c.mapMatrix (re A))ᵀ := rfl
    have hReH' : re H' = H := re.apply_symm_apply H
    have hReMul (A B : Matrix J J (𝓞 K)) : re (A * B) = re A * re B := map_mul re A B
    have hReOne : re 1 = 1 := map_one re
    refine ⟨re (U * W), (hU.mul hW).map re, ?_⟩
    change (((c.mapMatrix (re (U * W)))ᵀ * H) * re (U * W)) = 1
    calc
      _ = re ((((c.mapMatrix (U * W))ᵀ * H') * (U * W))) := by
        rw [hReMul (((c.mapMatrix (U * W))ᵀ) * H') (U * W),
          hReMul ((c.mapMatrix (U * W))ᵀ) H', hReAdj (U * W), hReH']
      _ = 1 := by rw [hStd', hReOne]

#print axioms quadraticLowRankUnimodularHermitianStandard

end

end K124
