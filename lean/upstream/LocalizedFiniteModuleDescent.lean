import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Localization.Basic

/-! Descend a finitely generated module along an ordinary commutative-ring localization. -/

namespace K124

noncomputable section

variable {R A N : Type} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
variable (S : Submonoid R) [IsLocalization S A]

/-- The elements that can be moved into an R-submodule by a denominator form
an A-submodule of a module over the localized ring A. -/
private def denominatorSaturation (M : Submodule R N) : Submodule A N where
  carrier := {x | ∃ s : S, (s : R) • x ∈ M}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, ?_⟩
    change ((s : R) * (t : R)) • (x + y) ∈ M
    rw [smul_add]
    apply M.add_mem
    · rw [mul_comm (s : R), mul_smul]
      exact M.smul_mem (t : R) hs
    · rw [mul_smul]
      exact M.smul_mem (s : R) ht
  smul_mem' := by
    rintro a x ⟨t, ht⟩
    obtain ⟨r, u, rfl⟩ := IsLocalization.exists_mk'_eq S a
    have hu : (u : R) • (IsLocalization.mk' A r u • x) = r • x := by
      rw [← algebraMap_smul A (u : R), smul_smul, mul_comm, IsLocalization.mk'_spec,
        algebraMap_smul]
    refine ⟨t * u, ?_⟩
    change ((t : R) * (u : R)) • (IsLocalization.mk' A r u • x) ∈ M
    rw [mul_smul, hu, smul_comm (t : R)]
    exact M.smul_mem r ht

/-- A finite module over a localization is the localization of the base-ring
span of any finite generating set. -/
theorem exists_finiteModule_localizedInclusion [Module.Finite A N] :
    ∃ M : Submodule R N, Module.Finite R M ∧ IsLocalizedModule S M.subtype := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite A N).fg_top
  let M : Submodule R N := Submodule.span R (s : Set N)
  let P : Submodule A N := denominatorSaturation S M
  have hSpan : Submodule.span A (s : Set N) ≤ P := by
    apply Submodule.span_le.2
    intro x hx
    exact ⟨1, by simpa using (Submodule.subset_span (R := R) hx : x ∈ M)⟩
  rw [hs] at hSpan
  refine ⟨M, Module.Finite.of_fg ⟨s, rfl⟩, ?_⟩
  refine {
    map_units := fun u ↦ ?_
    surj := fun y ↦ ?_
    exists_of_eq := fun h ↦ ⟨1, by rw [Subtype.ext h]⟩ }
  · let f : A →+* Module.End R N := Module.toModuleEnd R N
    have he : algebraMap R (Module.End R N) (u : R) = f (algebraMap R A (u : R)) := by
      ext y
      change (u : R) • y = (algebraMap R A (u : R)) • y
      exact (algebraMap_smul A (u : R) y).symm
    rw [he]
    exact (IsLocalization.map_units A u).map f
  · have hy : y ∈ P := hSpan (Submodule.mem_top : y ∈ (⊤ : Submodule A N))
    obtain ⟨u, hu⟩ := hy
    exact ⟨⟨⟨(u : R) • y, hu⟩, u⟩, rfl⟩

#print axioms exists_finiteModule_localizedInclusion

end

end K124
