import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace K124

open scoped BigOperators

/-- An equivariant surjection remains surjective on the invariants of a
finite group when the group order is invertible. -/
theorem invariantVectorLift
    {G F V W : Type*} [Group G] [Fintype G] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (rV : G →* V ≃ₗ[F] V) (rW : G →* W ≃ₗ[F] W)
    (f : V →ₗ[F] W) (hSurj : Function.Surjective f)
    (hEquiv : ∀ g v, f (rV g v) = rW g (f v))
    (hCard : (Fintype.card G : F) ≠ 0) (w : W) (hw : ∀ g, rW g w = w) :
    ∃ v, f v = w ∧ ∀ g, rV g v = v := by
  classical
  obtain ⟨u, hu⟩ := hSurj w
  let s := ∑ g : G, rV g u
  refine ⟨(Fintype.card G : F)⁻¹ • s, ?_, fun g => ?_⟩
  · rw [map_smul]
    change (Fintype.card G : F)⁻¹ • f (∑ g : G, rV g u) = w
    rw [map_sum]
    simp_rw [hEquiv, hu, hw, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hCard, one_smul]
  · rw [map_smul]
    congr 1
    change rV g (∑ h : G, rV h u) = ∑ h : G, rV h u
    rw [map_sum]
    have hProduct (h : G) : rV g (rV h u) = rV (g * h) u := by
      rw [map_mul, LinearEquiv.mul_apply]
    simp_rw [hProduct]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => rV h u)

/-- The invariant lift can also be made negative under an involution
preserving the invariant subspace. -/
theorem negativeInvariantVectorLift
    {G F V W : Type*} [Group G] [Fintype G] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (rV : G →* V ≃ₗ[F] V) (rW : G →* W ≃ₗ[F] W)
    (f : V →ₗ[F] W) (hSurj : Function.Surjective f)
    (hEquiv : ∀ g v, f (rV g v) = rW g (f v))
    (hCard : (Fintype.card G : F) ≠ 0) (hTwo : (2 : F) ≠ 0)
    (JV : V →ₗ[F] V) (JW : W →ₗ[F] W)
    (hJV : ∀ v, JV (JV v) = v) (hComm : ∀ v, f (JV v) = JW (f v))
    (hStable : ∀ v, (∀ g, rV g v = v) → ∀ g, rV g (JV v) = JV v)
    (w : W) (hw : ∀ g, rW g w = w) (hNegative : JW w = -w) :
    ∃ v, f v = w ∧ (∀ g, rV g v = v) ∧ JV v = -v := by
  obtain ⟨u, hu, hU⟩ := invariantVectorLift rV rW f hSurj hEquiv hCard w hw
  refine ⟨(2 : F)⁻¹ • (u - JV u), ?_, ?_, ?_⟩
  · rw [map_smul, map_sub, hComm, hu, hNegative, sub_neg_eq_add, ← two_smul F w,
      smul_smul, inv_mul_cancel₀ hTwo, one_smul]
  · intro g
    rw [map_smul, map_sub, hU, hStable u hU]
  · rw [map_smul, map_sub, hJV, ← neg_sub, smul_neg]

#print axioms invariantVectorLift
#print axioms negativeInvariantVectorLift

end K124
