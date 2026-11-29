import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

namespace K124

/-- On a procyclic group a continuous cocycle is a coboundary if its
value at a topological generator can be removed by a coboundary. -/
theorem coboundaryOnDensePowers {G M : Type*} [Group G] [AddCommGroup M]
    [TopologicalSpace G] [TopologicalSpace M] [T2Space M] [IsTopologicalAddGroup M]
    (ρ : G → M →+ M) (ρOne : ∀ m, ρ 1 m = m)
    (ρMul : ∀ g h m, ρ (g * h) m = ρ g (ρ h m))
    (ρCont : ∀ m, Continuous fun g => ρ g m)
    (z : G → M) (hzCont : Continuous z) (hz : ∀ g h, z (g * h) = z g + ρ g (z h))
    (τ : G) (hDense : DenseRange fun n : ℤ => τ ^ n)
    (hSolve : Function.Surjective fun m => ρ τ m - m) :
    ∃ m, ∀ g, z g = ρ g m - m := by
  obtain ⟨m, hm⟩ := hSolve (z τ)
  let w : G → M := fun g => z g - (ρ g m - m)
  have hw (g h : G) : w (g * h) = w g + ρ g (w h) := by
    dsimp [w]
    rw [hz, ρMul, map_sub, map_sub]
    abel
  have hwOne : w 1 = 0 := by
    have h := hw 1 1
    rw [one_mul, ρOne] at h
    have h' : w 1 + w 1 = w 1 + 0 := h.symm.trans (add_zero _).symm
    exact add_left_cancel h'
  have hInj (g : G) : Function.Injective (ρ g) := by
    apply Function.LeftInverse.injective (g := ρ g⁻¹)
    intro x
    rw [← ρMul, inv_mul_cancel, ρOne]
  let H : Subgroup G :=
    { carrier := {g | w g = 0}
      one_mem' := hwOne
      mul_mem' := by
        intro a b ha hb
        change w a = 0 at ha
        change w b = 0 at hb
        change w (a * b) = 0
        rw [hw, ha, hb, map_zero, add_zero]
      inv_mem' := by
        intro a ha
        change w a = 0 at ha
        change w a⁻¹ = 0
        apply hInj a
        have h := hw a a⁻¹
        rw [mul_inv_cancel, hwOne, ha, zero_add] at h
        rw [map_zero]
        exact h.symm }
  have hτ : τ ∈ H := sub_eq_zero.mpr hm.symm
  have hClosed : IsClosed (H : Set G) :=
    isClosed_eq (hzCont.sub ((ρCont m).sub continuous_const)) continuous_const
  have hRange : Set.range (fun n : ℤ => τ ^ n) ⊆ (H : Set G) := by
    rintro _ ⟨n, rfl⟩
    exact H.zpow_mem hτ n
  refine ⟨m, fun g => ?_⟩
  have hg : g ∈ H := closure_minimal hRange hClosed (hDense g)
  exact sub_eq_zero.mp hg

/-- A nonzero integral scalar acts surjectively on a quotient of the
fraction field by an integral submodule. -/
theorem scalarSurjectiveOnFractionQuotient {R K : Type*}
    [CommRing R] [Field K] [Algebra R K] (S : Submodule R K)
    (r : R) (hr : algebraMap R K r ≠ 0) : Function.Surjective fun m : K ⧸ S => r • m := by
  intro m
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S m
  refine ⟨Submodule.Quotient.mk ((algebraMap R K r)⁻¹ * x), ?_⟩
  change r • (Submodule.Quotient.mk ((algebraMap R K r)⁻¹ * x) : K ⧸ S) =
    Submodule.Quotient.mk x
  rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]

#print axioms coboundaryOnDensePowers
#print axioms scalarSurjectiveOnFractionQuotient

end K124
