import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

namespace K124

open scoped BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

private theorem orderedSquareDistanceSum (s : Finset ι) (v : ι → E) :
    (∑ i ∈ s, ∑ j ∈ s, ‖v i - v j‖ ^ (2 : ℕ)) =
      2 * (s.card : ℝ) * (∑ i ∈ s, ‖v i‖ ^ (2 : ℕ)) - 2 * ‖∑ i ∈ s, v i‖ ^ (2 : ℕ) := by
  have oneRow (i : ι) :
      (∑ j ∈ s, ‖v i - v j‖ ^ (2 : ℕ)) = (s.card : ℝ) * ‖v i‖ ^ (2 : ℕ) -
        2 * ⟪v i, ∑ j ∈ s, v j⟫_ℝ + (∑ j ∈ s, ‖v j‖ ^ (2 : ℕ)) := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
  simp_rw [oneRow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← sum_inner, Finset.sum_const, nsmul_eq_mul, real_inner_self_eq_norm_sq]
  ring

private theorem packingUnclippedWeightLeOne (s : Finset ι) (v : ι → E)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 ≤ ‖v i - v j‖ ^ (2 : ℕ)) :
    (∑ i ∈ s, (1 - ‖v i‖ ^ (2 : ℕ))) ≤ 1 := by
  classical
  by_cases hs : s.Nonempty
  · have hc : 0 < s.card := Finset.card_pos.mpr hs
    have hcr : 0 < (s.card : ℝ) := by exact_mod_cast hc
    have rows (i : ι) (hi : i ∈ s) :
        2 * ((s.card : ℝ) - 1) ≤ ∑ j ∈ s, ‖v i - v j‖ ^ (2 : ℕ) := by
      calc
        _ = ∑ j ∈ s.erase i, (2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi, Nat.cast_sub hc]
          simp only [Nat.cast_one]
          ring
        _ ≤ ∑ j ∈ s.erase i, ‖v i - v j‖ ^ (2 : ℕ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
          exact hsep i hi j hmem hne.symm
        _ = ∑ j ∈ s, ‖v i - v j‖ ^ (2 : ℕ) := by
          simpa only [sub_self, norm_zero, pow_two, zero_mul, add_zero] using
            Finset.sum_erase_add s (fun j => ‖v i - v j‖ ^ (2 : ℕ)) hi
    have hbound := Finset.sum_le_sum rows
    rw [Finset.sum_const, nsmul_eq_mul, orderedSquareDistanceSum] at hbound
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    apply le_of_mul_le_mul_left ?_ hcr
    nlinarith [sq_nonneg ‖∑ i ∈ s, v i‖]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Blichfeldt's truncated quadratic weight has mass at most one on
any finite set of points whose squared pairwise distances are at least two. -/
theorem blichfeldtPackingWeightLeOne (s : Finset ι) (v : ι → E)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 ≤ ‖v i - v j‖ ^ (2 : ℕ)) :
    (∑ i ∈ s, max (1 - ‖v i‖ ^ (2 : ℕ)) 0) ≤ 1 := by
  classical
  let t := s.filter fun i => 0 ≤ 1 - ‖v i‖ ^ (2 : ℕ)
  have he : (∑ i ∈ s, max (1 - ‖v i‖ ^ (2 : ℕ)) 0) = ∑ i ∈ t, (1 - ‖v i‖ ^ (2 : ℕ)) := by
    dsimp only [t]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ 1 - ‖v i‖ ^ (2 : ℕ)
    · simp [hi]
    · simp [hi, max_eq_right (le_of_not_ge hi)]
  rw [he]
  exact packingUnclippedWeightLeOne t v fun i hi j hj =>
    hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1

#print axioms blichfeldtPackingWeightLeOne

end K124
