import UnitarySingleClassEvaluation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Identify vector-valued level forms with families of scalar forms of the dual type. -/

namespace K124

open GlobalTheory.BCT.TraceBlocks
open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4000000

variable {H A G V : Type} [Group H] [Group A] [Group G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (j : H →* A) (i : H →* G) (ρ : Representation ℂ A V) (L : Subgroup G)

local instance : Module.Free ℂ V := Module.Free.of_divisionRing ℂ V

local instance : Module.IsReflexive ℂ V := Module.IsReflexive.of_finite_of_free ℂ V

/-- The linear families of scalar functions which are left invariant under the
diagonal rational group, right invariant at level, and have the given dual
archimedean transformation law. -/
def archimedeanLevelFamilies : Submodule ℂ (Module.Dual ℂ V →ₗ[ℂ] (A × G → ℂ)) where
  carrier := {F |
    (∀ u h a g, F u (j h * a, i h * g) = F u (a, g)) ∧
    (∀ u k, k ∈ L → ∀ a g, F u (a, g * k) = F u (a, g)) ∧
    (∀ u a b g, F u (a * b, g) = F (u.comp (ρ b⁻¹)) (a, g))}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro F T ⟨hF, hFK, hFA⟩ ⟨hT, hTK, hTA⟩
    exact ⟨fun u h a g => congrArg₂ (fun x y : ℂ => x + y) (hF u h a g) (hT u h a g),
      fun u k hk a g => congrArg₂ (fun x y : ℂ => x + y) (hFK u k hk a g) (hTK u k hk a g),
      fun u a b g => congrArg₂ (fun x y : ℂ => x + y) (hFA u a b g) (hTA u a b g)⟩
  smul_mem' := by
    rintro s F ⟨hF, hFK, hFA⟩
    exact ⟨fun u h a g => congrArg (s * ·) (hF u h a g),
      fun u k hk a g => congrArg (s * ·) (hFK u k hk a g),
      fun u a b g => congrArg (s * ·) (hFA u a b g)⟩

/-- At a finite adelic point, recover the vector from the evaluation functional
on its full archimedean dual type. -/
def vectorOfArchimedeanFamily (F : archimedeanLevelFamilies j i ρ L) (g : G) : V :=
  (Module.evalEquiv ℂ V).symm (((LinearMap.proj (1, g)).comp F.val))

@[simp]
theorem vectorOfArchimedeanFamily_eval (F : archimedeanLevelFamilies j i ρ L)
    (g : G) (u : Module.Dual ℂ V) : u (vectorOfArchimedeanFamily j i ρ L F g) = F.val u (1, g) := by
  exact Module.apply_evalEquiv_symm_apply ℂ V u ((LinearMap.proj (1, g)).comp F.val)

/-- A scalar automorphic family of the indicated archimedean type gives a
vector-valued algebraic form at the same finite level. -/
def algebraicFormOfArchimedeanFamily (F : archimedeanLevelFamilies j i ρ L) :
    eqvM i (ρ.comp j) L := by
  let f := vectorOfArchimedeanFamily j i ρ L F
  refine ⟨f, ?_, ?_⟩
  · intro h g
    apply (Module.evalEquiv ℂ V).injective
    apply LinearMap.ext
    intro u
    change u (f (i h * g)) = u (ρ (j h) (f g))
    have hDiag := F.property.1 u h (j h)⁻¹ g
    rw [mul_inv_cancel] at hDiag
    have hArch := F.property.2.2 u 1 (j h)⁻¹ g
    rw [one_mul, inv_inv] at hArch
    change u (f (i h * g)) = (u.comp (ρ (j h))) (f g)
    simp only [f, vectorOfArchimedeanFamily_eval]
    exact hDiag.trans hArch
  · intro k hk g
    apply (Module.evalEquiv ℂ V).injective
    apply LinearMap.ext
    intro u
    change u (f (g * k)) = u (f g)
    simp only [f, vectorOfArchimedeanFamily_eval]
    exact F.property.2.1 u k hk 1 g

/-- The lift loses no nonzero family, since the action at infinity recovers
its values from the slice at the archimedean identity. -/
theorem algebraicFormOfArchimedeanFamily_injective :
    Function.Injective (algebraicFormOfArchimedeanFamily j i ρ L) := by
  intro F T h
  apply Subtype.ext
  ext u p
  obtain ⟨a, g⟩ := p
  have hf := F.property.2.2 u 1 a g
  have ht := T.property.2.2 u 1 a g
  rw [one_mul] at hf ht
  rw [hf, ht]
  simpa only [algebraicFormOfArchimedeanFamily, vectorOfArchimedeanFamily_eval] using
    congrArg (fun f : eqvM i (ρ.comp j) L => (u.comp (ρ a⁻¹)) (f.val g)) h

/-- A finite sum of right translates acts on the resulting algebraic form by
the scalar determined on the automorphic family. -/
theorem algebraicFormOfArchimedeanFamily_eigenvalue {I : Type*} [Fintype I]
    (F : archimedeanLevelFamilies j i ρ L) (t : I → G) (a : ℂ)
    (hEig : ∀ u g, (∑ k, F.val u (1, g * t k)) = a * F.val u (1, g)) (g : G) :
    let f := algebraicFormOfArchimedeanFamily j i ρ L F
    (∑ k, f.val (g * t k)) = a • f.val g := by
  apply (Module.evalEquiv ℂ V).injective
  apply LinearMap.ext
  intro u
  change u (∑ k, vectorOfArchimedeanFamily j i ρ L F (g * t k)) =
    u (a • vectorOfArchimedeanFamily j i ρ L F g)
  simpa only [map_sum, map_smul, smul_eq_mul, vectorOfArchimedeanFamily_eval] using hEig u g

#print axioms algebraicFormOfArchimedeanFamily
#print axioms algebraicFormOfArchimedeanFamily_injective
#print axioms algebraicFormOfArchimedeanFamily_eigenvalue

end

end K124
