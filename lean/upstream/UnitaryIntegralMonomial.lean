import QuadraticIntegralHermitianNorm

namespace K124

open NumberField InfinitePlace Matrix Module
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The norm of an integral element of an imaginary quadratic field is a
natural number, and it vanishes exactly when the element vanishes. -/
theorem quadraticIntegerConjugateMul (K : Type) [Field K] [NumberField K] [IsCMField K]
    (hTwo : finrank ℚ K = 2) (w : {v : InfinitePlace K // IsComplex v}) (a : 𝓞 K) :
    ∃ n : ℕ, IsCMField.ringOfIntegersComplexConj K a * a = (n : 𝓞 K) ∧ (n = 0 ↔ a = 0) := by
  let ρ := complexPlaceIntegerHom K w
  let c := IsCMField.ringOfIntegersComplexConj K
  have hInj : Function.Injective ρ := w.val.embedding.injective.comp
    (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hStar : ρ (c a) = star (ρ a) := by simp [c, ρ, complexPlaceIntegerHom]
  have hMap : ρ (c a * a) = (Complex.normSq (ρ a) : ℂ) := by
    rw [map_mul, hStar, mul_comm]
    exact Complex.mul_conj _
  have hReal : (ρ (c a * a)).im = 0 := by simp [hMap]
  obtain ⟨z, hz⟩ := complexPlaceIntegerOfReal K hTwo w (c a * a) hReal
  have hZ : ρ (c a * a) = (z : ℂ) := hz
  have hzRe : Complex.normSq (ρ a) = (z : ℝ) := by
    rw [hMap] at hZ
    simpa using congrArg Complex.re hZ
  have hz0 : 0 ≤ z := by
    exact_mod_cast (hzRe ▸ Complex.normSq_nonneg (ρ a))
  have hzNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  have hnRe : Complex.normSq (ρ a) = (z.toNat : ℝ) := by
    calc
      _ = (z : ℝ) := hzRe
      _ = _ := by
        exact_mod_cast hzNat.symm
  refine ⟨z.toNat, hInj ?_, ?_⟩
  · rw [hMap, hnRe, map_natCast]
    norm_cast
  · constructor
    · intro hn
      apply hInj
      rw [map_zero]
      apply Complex.normSq_eq_zero.mp
      rw [hnRe, hn, Nat.cast_zero]
    · intro ha
      have hn : (z.toNat : ℝ) = 0 := by
        rw [← hnRe, ha, map_zero, Complex.normSq_zero]
      exact_mod_cast hn

/-- An integral unitary matrix over an imaginary quadratic field is a
permutation matrix with a norm-one factor on each column, and conversely. -/
theorem quadraticIntegralUnitary_iff_monomial (K : Type) [Field K] [NumberField K] [IsCMField K]
    (hTwo : finrank ℚ K = 2) (w : {v : InfinitePlace K // IsComplex v})
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (𝓞 K)) :
    (((IsCMField.ringOfIntegersComplexConj K).toRingHom.mapMatrix M)ᵀ * M = 1) ↔
      ∃ (σ : Equiv.Perm ι) (d : ι → 𝓞 K),
        (∀ j, IsCMField.ringOfIntegersComplexConj K (d j) * d j = 1) ∧
        ∀ i j, M i j = if i = σ j then d j else 0 := by
  classical
  let c := IsCMField.ringOfIntegersComplexConj K
  change (c.toRingHom.mapMatrix M)ᵀ * M = 1 ↔ _
  constructor
  · intro hU
    choose N hN hZero using quadraticIntegerConjugateMul K hTwo w
    have hNorm (a : 𝓞 K) : c a * a = (N a : 𝓞 K) := hN a
    have hCol (j : ι) : ∃ a : ι, c (M a j) * M a j = 1 ∧ ∀ i ≠ a, M i j = 0 := by
      have hDiag := congrArg (fun A : Matrix ι ι (𝓞 K) => A j j) hU
      change (∑ i, c (M i j) * M i j) = (1 : Matrix ι ι (𝓞 K)) j j at hDiag
      simp only [Matrix.one_apply_eq, hNorm] at hDiag
      have hSum : ∑ i, N (M i j) = 1 := by
        have hCast : ((∑ i, N (M i j) : ℕ) : 𝓞 K) = 1 := by
          simpa only [Nat.cast_sum] using hDiag
        exact_mod_cast hCast
      obtain ⟨a, ha⟩ : ∃ i, 0 < N (M i j) := by
        by_contra h
        have hz (i : ι) : N (M i j) = 0 := by
          by_contra hi
          exact h ⟨i, Nat.pos_of_ne_zero hi⟩
        simp [hz] at hSum
      have hErase := Finset.sum_erase_add Finset.univ (fun i => N (M i j)) (Finset.mem_univ a)
      have hOne : N (M a j) = 1 := by omega
      have hRest : ∑ i ∈ Finset.univ.erase a, N (M i j) = 0 := by omega
      refine ⟨a, by rw [hNorm, hOne, Nat.cast_one], fun i hi => (hZero (M i j)).mp ?_⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Nat.zero_le (N (M k j)))).mp
        hRest i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    choose s hs hOff using hCol
    have hInj : Function.Injective s := by
      intro j k hjk
      by_contra hne
      have hOffDiag := congrArg (fun A : Matrix ι ι (𝓞 K) => A j k) hU
      change (∑ i, c (M i j) * M i k) = (1 : Matrix ι ι (𝓞 K)) j k at hOffDiag
      rw [Matrix.one_apply_ne hne] at hOffDiag
      have hSingle : (∑ i, c (M i j) * M i k) = c (M (s j) j) * M (s j) k := by
        apply Finset.sum_eq_single (s j)
        · intro i _ hi
          rw [hOff j i hi, map_zero, zero_mul]
        · intro hi
          exact (hi (Finset.mem_univ _)).elim
      rw [hSingle, hjk] at hOffDiag
      rcases mul_eq_zero.mp hOffDiag with hz | hz
      · have ht := hs j
        rw [hjk, hz, zero_mul] at ht
        exact zero_ne_one ht
      · have ht := hs k
        rw [hz, mul_zero] at ht
        exact zero_ne_one ht
    let σ : Equiv.Perm ι := Equiv.ofBijective s ⟨hInj, Finite.injective_iff_surjective.mp hInj⟩
    refine ⟨σ, fun j => M (s j) j, hs, ?_⟩
    intro i j
    change M i j = if i = s j then M (s j) j else 0
    split <;> rename_i h
    · rw [h]
    · exact hOff j i h
  · rintro ⟨σ, d, hd, hM⟩
    ext j k : 1
    change (∑ i, c (M i j) * M i k) = (1 : Matrix ι ι (𝓞 K)) j k
    rw [Finset.sum_eq_single (σ j)]
    · by_cases h : j = k
      · subst k
        have hVal := hM (σ j) j
        rw [if_pos rfl] at hVal
        rw [hVal, Matrix.one_apply_eq]
        exact hd j
      · have hs : σ j ≠ σ k := fun e => h (σ.injective e)
        rw [hM (σ j) k, if_neg hs, mul_zero, Matrix.one_apply_ne h]
    · intro i _ hi
      rw [hM i j, if_neg hi, map_zero, zero_mul]
    · intro hi
      exact (hi (Finset.mem_univ _)).elim

#print axioms quadraticIntegerConjugateMul
#print axioms quadraticIntegralUnitary_iff_monomial

end
end K124
