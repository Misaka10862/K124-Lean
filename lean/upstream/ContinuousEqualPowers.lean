import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Separation.Connected

namespace K124

open Polynomial

private theorem constantOfPowerConstant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℂ} (hf : Continuous f) {n : ℕ} (hn : 0 < n) {b : ℂ}
    (h : ∀ x, f x ^ n = b) (x y : X) : f x = f y := by
  classical
  let p : ℂ[X] := Polynomial.X ^ n - C b
  have hp : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn b
  have hFinite : (Set.range f).Finite := by
    refine p.roots.toFinset.finite_toSet.subset ?_
    rintro _ ⟨z, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (by
      simp [Polynomial.IsRoot.def, p, h z]))
  by_contra hne
  exact ((isPreconnected_range hf).infinite_of_nontrivial
    ⟨f x, Set.mem_range_self x, f y, Set.mem_range_self y, hne⟩) hFinite

/-- Equality of fixed positive powers up to a constant makes two nowhere-zero
continuous functions on a connected domain proportional. -/
theorem proportionalOfContinuousPowers {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (x₀ : X) {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ x, f x ≠ 0) (hg₀ : ∀ x, g x ≠ 0) {n : ℕ} (hn : 0 < n) {b : ℂ}
    (h : ∀ x, f x ^ n = b * g x ^ n) : ∃ a : ℂ, a ≠ 0 ∧ ∀ x, f x = a * g x := by
  have hr (x : X) : (f x / g x) ^ n = b := by
    rw [div_pow, h x]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (hg₀ x))
  refine ⟨f x₀ / g x₀, div_ne_zero (hf₀ x₀) (hg₀ x₀), fun x => ?_⟩
  exact (div_eq_iff (hg₀ x)).mp
    (constantOfPowerConstant (hf.div hg hg₀) hn hr x x₀)

#print axioms proportionalOfContinuousPowers

end K124
