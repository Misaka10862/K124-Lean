import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Algebra.Ring.Basic

namespace K124

/-- An equivariant injection into the full torsion coefficient module
preserves a nonzero value on the kernel of the residual character. -/
theorem noGlobalCoboundaryOfTorsionImage {G F M : Type*}
    [Field F] [AddCommGroup M]
    (ℓ : ℕ) (χ : G → F) (ρ : G → M →+ M)
    (i : F →+ M) (hi : Function.Injective i)
    (hAction : ∀ g x, ρ g (i x) = i (χ g * x))
    (hImageTorsion : ∀ x, ℓ • i x = 0)
    (hTorsionLift : ∀ m : M, ℓ • m = 0 → ∃ x : F, i x = m)
    (hInv : ∀ m : M, (∀ g, ρ g m = m) → m = 0)
    (z : G → F) (g₀ : G) (hg₀ : z g₀ ≠ 0) (hgTrivial : χ g₀ = 1) :
    ¬ (∃ m : M, ∀ g, i (z g) = ρ g m - m) := by
  rintro ⟨m, hm⟩
  have hmTorsion : ℓ • m = 0 := by
    apply hInv
    intro g
    have h := congrArg (ℓ • ·) (hm g)
    change ℓ • i (z g) = ℓ • (ρ g m - m) at h
    rw [hImageTorsion, nsmul_sub, ← map_nsmul] at h
    exact sub_eq_zero.mp h.symm
  obtain ⟨x, rfl⟩ := hTorsionLift m hmTorsion
  have h := hm g₀
  rw [hAction, hgTrivial, one_mul, sub_self, ← map_zero i] at h
  exact hg₀ (hi h)

/-- Embed a nontrivial torsion cocycle in the larger coefficient module.
Trivial invariants ensure that a hypothetical global coboundary already
comes from the torsion submodule. -/
theorem liftNontrivialTorsionCocycle {G F M : Type*}
    [Group G] [Field F] [AddCommGroup M]
    [TopologicalSpace G] [TopologicalSpace F] [TopologicalSpace M]
    (ℓ : ℕ) (χ : G → F) (ρ : G → M →+ M)
    (i : F →+ M) (hi : Function.Injective i) (hiCont : Continuous i)
    (hAction : ∀ g x, ρ g (i x) = i (χ g * x))
    (hImageTorsion : ∀ x, ℓ • i x = 0)
    (hTorsionLift : ∀ m : M, ℓ • m = 0 → ∃ x : F, i x = m)
    (hInv : ∀ m : M, (∀ g, ρ g m = m) → m = 0)
    (localGroups : Set (Subgroup G)) (z : G → F) (hzCont : Continuous z)
    (hz : ∀ g h, z (g * h) = z g + χ g * z h)
    (hLocal : ∀ D ∈ localGroups, ∃ x : F, ∀ g : G, g ∈ D → z g = χ g * x - x)
    (g₀ : G) (hg₀ : z g₀ ≠ 0) (hgTrivial : χ g₀ = 1) :
    ∃ w : G → M, Continuous w ∧
      (∀ g h, w (g * h) = w g + ρ g (w h)) ∧
      (∀ D ∈ localGroups, ∃ m : M, ∀ g : G, g ∈ D → w g = ρ g m - m) ∧
      ¬ (∃ m : M, ∀ g, w g = ρ g m - m) := by
  refine ⟨i ∘ z, hiCont.comp hzCont, ?_, ?_, ?_⟩
  · intro g h
    change i (z (g * h)) = i (z g) + ρ g (i (z h))
    rw [hz, map_add, hAction]
  · intro D hD
    obtain ⟨x, hx⟩ := hLocal D hD
    refine ⟨i x, fun g hg => ?_⟩
    change i (z g) = ρ g (i x) - i x
    rw [hx g hg, map_sub, hAction]
  · exact noGlobalCoboundaryOfTorsionImage ℓ χ ρ i hi hAction hImageTorsion
      hTorsionLift hInv z g₀ hg₀ hgTrivial

#print axioms noGlobalCoboundaryOfTorsionImage
#print axioms liftNontrivialTorsionCocycle

end K124
