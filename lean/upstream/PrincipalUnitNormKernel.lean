import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.Ring

/-! A trace-one element gives an explicit norm-kernel calculation within principal units. -/

namespace K124

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- For a quadratic involution with a trace-one element, a principal unit
of norm one is a ratio of principal units with the same congruence bound. -/
theorem principalUnitNormKernel (σ : R →+* R) (hσσ : ∀ x, σ (σ x) = x)
    (c : R) (hc : c + σ c = 1) (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R)
    (u : R) (hu : u - 1 ∈ I) (hN : u * σ u = 1) :
    ∃ v : Rˣ, (v : R) - 1 ∈ I ∧ (v : R) = u * σ (v : R) := by
  let v := c + u * σ c
  have hDiff : v - 1 = (u - 1) * σ c := by
    calc
      v - 1 = v - (c + σ c) := congrArg (v - ·) hc.symm
      _ = (u - 1) * σ c := by dsimp [v]; ring
  have hMem : v - 1 ∈ I := by
    rw [hDiff, mul_comm]
    exact I.mul_mem_left _ hu
  have hU : IsUnit v := by
    by_contra h
    have hv : v ∈ IsLocalRing.maximalIdeal R := h
    have hOne := (IsLocalRing.maximalIdeal R).sub_mem hv (hI hMem)
    rw [sub_sub_cancel] at hOne
    exact ((IsLocalRing.maximalIdeal R).ne_top_iff_one.mp
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top) hOne
  refine ⟨hU.unit, ?_, ?_⟩
  · simpa only [hU.unit_spec] using hMem
  · rw [hU.unit_spec]
    change c + u * σ c = u * σ (c + u * σ c)
    rw [map_add, map_mul, hσσ, mul_add, ← mul_assoc, hN, one_mul, add_comm]

/-- A character invariant under conjugation on principal units kills
the norm kernel on those principal units. -/
theorem principalUnitCharacter_trivialOnNormKernel {C : Type*} [Group C]
    (σ : R →+* R) (hσσ : ∀ x, σ (σ x) = x)
    (c : R) (hc : c + σ c = 1) (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R)
    (θ : Rˣ →* C)
    (hθ : ∀ v : Rˣ, (v : R) - 1 ∈ I → θ (Units.map σ.toMonoidHom v) = θ v)
    (u : Rˣ) (hu : (u : R) - 1 ∈ I) (hN : (u : R) * σ (u : R) = 1) : θ u = 1 := by
  obtain ⟨v, hv, hRatio⟩ := principalUnitNormKernel σ hσσ c hc I hI (u : R) hu hN
  have h : u * Units.map σ.toMonoidHom v = v := Units.ext hRatio.symm
  have hVal := congrArg θ h
  rw [map_mul, hθ v hv] at hVal
  exact mul_right_cancel (hVal.trans (one_mul (θ v)).symm)

#print axioms principalUnitNormKernel
#print axioms principalUnitCharacter_trivialOnNormKernel

end K124
