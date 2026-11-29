import SingleComplexPlaceLattice
import Mathlib.Analysis.Matrix.PosDef

namespace K124

open NumberField InfinitePlace Module Matrix Algebra
open scoped BigOperators Classical ComplexConjugate ComplexOrder

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- The complex embedding restricted to the ring of integers. -/
abbrev complexPlaceIntegerHom (w : {v : InfinitePlace K // IsComplex v}) : (𝓞 K) →+* ℂ :=
  w.val.embedding.comp (algebraMap (𝓞 K) K)

/-- A real value in the embedded integer ring of an imaginary quadratic field is an integer. -/
theorem complexPlaceIntegerOfReal [IsCMField K] (hTwo : finrank ℚ K = 2)
    (w : {v : InfinitePlace K // IsComplex v}) (a : 𝓞 K)
    (ha : (complexPlaceIntegerHom K w a).im = 0) :
    ∃ z : ℤ, complexPlaceIntegerHom K w a = (z : ℂ) := by
  let F := maximalRealSubfield K
  have hRank : finrank ℚ F = 1 := by
    have h := Module.finrank_mul_finrank ℚ F K
    rw [IsQuadraticExtension.finrank_eq_two F K, hTwo] at h
    omega
  have hFix : IsCMField.complexConj K (a : K) = (a : K) := by
    apply w.val.embedding.injective
    rw [IsCMField.complexEmbedding_complexConj]
    apply Complex.ext
    · rfl
    · change -(complexPlaceIntegerHom K w a).im = (complexPlaceIntegerHom K w a).im
      rw [ha, neg_zero]
  have hMem : (a : K) ∈ F := (IsCMField.complexConj_eq_self_iff K _).mp hFix
  obtain ⟨q, hqF⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hRank).surjective
    (⟨(a : K), hMem⟩ : F)
  have hq : algebraMap ℚ K q = (a : K) := by
    rw [IsScalarTower.algebraMap_apply ℚ F K, hqF]
    rfl
  have hqK : IsIntegral ℤ (algebraMap ℚ K q) := by
    rw [hq]
    exact a.isIntegral_coe
  have hqInt : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ K)).mp hqK
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hqInt
  refine ⟨z, ?_⟩
  change w.val.embedding (a : K) = (z : ℂ)
  rw [← hq, ← hz, ← IsScalarTower.algebraMap_apply ℤ ℚ K]
  simp

/-- The integral sesquilinear pairing defined by a Gram matrix. -/
def hermitianIntegerPairing [IsCMField K] {ι : Type*} [Fintype ι]
    (H : Matrix ι ι (𝓞 K)) (x y : ι → 𝓞 K) : 𝓞 K :=
  (fun i => IsCMField.ringOfIntegersComplexConj K (x i)) ⬝ᵥ (H *ᵥ y)

/-- The integral pairing has the usual Hermitian matrix formula after embedding. -/
theorem complexPlaceHermitianIntegerPairing [IsCMField K]
    (w : {v : InfinitePlace K // IsComplex v}) {ι : Type*} [Fintype ι]
    (H : Matrix ι ι (𝓞 K)) (x y : ι → 𝓞 K) :
    complexPlaceIntegerHom K w (hermitianIntegerPairing K H x y) =
      star (complexPlaceIntegerHom K w ∘ x) ⬝ᵥ
        ((complexPlaceIntegerHom K w).mapMatrix H *ᵥ (complexPlaceIntegerHom K w ∘ y)) := by
  simp [hermitianIntegerPairing, complexPlaceIntegerHom, dotProduct, Matrix.mulVec,
    Function.comp_def, Pi.star_apply]

/-- An integral Hermitian Gram matrix with positive definite complex image
takes nonnegative integer quadratic-form values on the embedded integer coordinates. -/
theorem quadraticIntegralHermitianNorm [IsCMField K] (hTwo : finrank ℚ K = 2)
    (w : {v : InfinitePlace K // IsComplex v}) {ι : Type*} [Fintype ι]
    (H : Matrix ι ι (𝓞 K)) (hPos : ((complexPlaceIntegerHom K w).mapMatrix H).PosDef)
    (x : ι → 𝓞 K) :
    ∃ n : ℕ, ((star (complexPlaceIntegerHom K w ∘ x)) ⬝ᵥ
      ((complexPlaceIntegerHom K w).mapMatrix H *ᵥ (complexPlaceIntegerHom K w ∘ x))).re = n := by
  let ρ := complexPlaceIntegerHom K w
  let y := ρ ∘ x
  let a := hermitianIntegerPairing K H x x
  have hMap : ρ a = star y ⬝ᵥ (ρ.mapMatrix H *ᵥ y) := complexPlaceHermitianIntegerPairing K w H x x
  have hNonneg := (RCLike.nonneg_iff.mp (hPos.posSemidef.dotProduct_mulVec_nonneg y))
  have hIm : (ρ a).im = 0 := by rw [hMap]; exact hNonneg.2
  obtain ⟨m, hm⟩ := complexPlaceIntegerOfReal K hTwo w a hIm
  have hmRe : (ρ a).re = (m : ℝ) := by
    change (complexPlaceIntegerHom K w a).re = _
    rw [hm]
    simp
  have hn : 0 ≤ (m : ℝ) := by
    rw [← hmRe, hMap]
    exact hNonneg.1
  have hnInt : 0 ≤ m := by exact_mod_cast hn
  have hNat : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnInt
  refine ⟨m.toNat, ?_⟩
  change (star y ⬝ᵥ (ρ.mapMatrix H *ᵥ y)).re = _
  rw [← hMap, hmRe, hNat]

#print axioms complexPlaceIntegerOfReal
#print axioms complexPlaceHermitianIntegerPairing
#print axioms quadraticIntegralHermitianNorm

end

end K124
