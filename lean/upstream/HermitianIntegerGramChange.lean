import HermitianAdaptedIntegerBasis
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

namespace K124

open NumberField InfinitePlace Module Matrix
open scoped Classical ComplexOrder

noncomputable section

variable (K : Type*) [Field K] [NumberField K] [IsCMField K]

/-- The pairing over the integer ring inherits Hermitian symmetry from its complex image. -/
theorem hermitianIntegerPairing_swap {ι : Type*} [Fintype ι]
    (w : {v : InfinitePlace K // IsComplex v}) (H : Matrix ι ι (𝓞 K))
    (hPos : ((complexPlaceIntegerHom K w).mapMatrix H).PosDef) (x y : ι → 𝓞 K) :
    IsCMField.ringOfIntegersComplexConj K (hermitianIntegerPairing K H x y) =
      hermitianIntegerPairing K H y x := by
  let ρ := complexPlaceIntegerHom K w
  have hInj : Function.Injective ρ := w.val.embedding.injective.comp
    (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hStar (a : 𝓞 K) : ρ (IsCMField.ringOfIntegersComplexConj K a) = star (ρ a) := by
    simp [ρ, complexPlaceIntegerHom]
  apply hInj
  rw [hStar]
  change star (complexPlaceIntegerHom K w (hermitianIntegerPairing K H x y)) =
    complexPlaceIntegerHom K w (hermitianIntegerPairing K H y x)
  rw [complexPlaceHermitianIntegerPairing, complexPlaceHermitianIntegerPairing]
  let G := ρ.mapMatrix H
  let z := ρ ∘ x
  let t := ρ ∘ y
  change star (star z ⬝ᵥ (G *ᵥ t)) = star t ⬝ᵥ (G *ᵥ z)
  have hG : Gᴴ = G := hPos.isHermitian.eq
  rw [star_dotProduct, star_star, star_mulVec, hG, ← dotProduct_mulVec]

/-- An integral basis adapted to a unit line provides an invertible congruence
to a block diagonal matrix with a positive unimodular complementary block. -/
theorem positiveHermitianGramSplitOfBasis (hTwo : finrank ℚ K = 2)
    (w : {v : InfinitePlace K // IsComplex v}) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (𝓞 K))
    (hPos : ((complexPlaceIntegerHom K w).mapMatrix H).PosDef) (hDet : IsUnit H.det)
    (b : Basis (Unit ⊕ ι) (𝓞 K) ((Unit ⊕ ι) → 𝓞 K))
    (hOne : hermitianIntegerPairing K H (b (Sum.inl ())) (b (Sum.inl ())) = 1)
    (hOrth : ∀ j, hermitianIntegerPairing K H (b (Sum.inl ())) (b (Sum.inr j)) = 0) :
    ∃ (U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (𝓞 K)) (D : Matrix ι ι (𝓞 K)),
      IsUnit U ∧ ((complexPlaceIntegerHom K w).mapMatrix D).PosDef ∧ D.det = 1 ∧
        ((((IsCMField.ringOfIntegersComplexConj K).toRingHom.mapMatrix U)ᵀ * H) * U =
          Matrix.fromBlocks (1 : Matrix Unit Unit (𝓞 K)) 0 0 D) := by
  let c := (IsCMField.ringOfIntegersComplexConj K).toRingHom
  let A := b.equivFun.symm
  let U := A.toLinearMap.toMatrix'
  let D : Matrix ι ι (𝓞 K) := Matrix.of fun i j => hermitianIntegerPairing K H (b (Sum.inr i)) (b (Sum.inr j))
  have hU : IsUnit U := LinearMap.isUnit_toMatrix'_iff.mpr
    ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv A, rfl⟩
  have hColumn (j : Unit ⊕ ι) : (fun i => U i j) = b j := by
    have hSingle : b.equivFun (b j) = Pi.single j 1 := by
      ext i
      simp [Pi.single_apply, eq_comm]
    funext i
    change A.toLinearMap.toMatrix' i j = b j i
    rw [LinearMap.toMatrix'_apply, ← hSingle]
    exact congrFun (b.equivFun.symm_apply_apply (b j)) i
  have hEntry (i j : Unit ⊕ ι) : (((c.mapMatrix U)ᵀ * H) * U) i j =
      hermitianIntegerPairing K H (b i) (b j) := by
    rw [← hColumn i, ← hColumn j, hermitianIntegerPairing, dotProduct_mulVec]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, c]
  have hBlock : (((c.mapMatrix U)ᵀ * H) * U) = Matrix.fromBlocks (1 : Matrix Unit Unit (𝓞 K)) 0 0 D := by
    apply Matrix.ext
    intro i j
    rw [hEntry]
    rcases i with i | i <;> rcases j with j | j
    · cases i
      cases j
      simpa [Matrix.fromBlocks] using hOne
    · cases i
      simpa [Matrix.fromBlocks] using hOrth j
    · cases j
      have h := hermitianIntegerPairing_swap K w H hPos (b (Sum.inl ())) (b (Sum.inr i))
      rw [hOrth i, map_zero] at h
      simpa [Matrix.fromBlocks] using h.symm
    · rfl
  obtain ⟨hD, hd⟩ := positiveIntegralHermitianComplement K hTwo w H U D hPos hDet hU hBlock
  exact ⟨U, D, hU, hD, hd, hBlock⟩

#print axioms hermitianIntegerPairing_swap
#print axioms positiveHermitianGramSplitOfBasis

end

end K124
