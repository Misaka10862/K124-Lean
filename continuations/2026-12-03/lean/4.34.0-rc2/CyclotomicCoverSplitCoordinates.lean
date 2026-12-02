import CyclotomicCoverSplitAlgebra

/-!
# Coordinates and component idempotents on the split cyclotomic cover

Target: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The algebra is the actual tensor product `A ⊗[R] A`, where
`A = AdjoinRoot (cyclotomic ℓ R)`. No cohomological descent assertion is used.
The results give the component maps, reconstruction, and orthogonal
idempotents needed before a Cech/descent construction can be undertaken.
-/

namespace K124

open Algebra Polynomial
open scoped TensorProduct BigOperators

noncomputable section

variable (ℓ : ℕ) [Fact ℓ.Prime]
variable (R : Type) [CommRing R]

local notation "Cover(" n "," S ")" => AdjoinRoot (cyclotomic n S)
local notation "CoverSquare(" n "," S ")" => Cover(n, S) ⊗[S] Cover(n, S)

variable [IsDomain (AdjoinRoot (cyclotomic ℓ R))]

local instance : DecidableEq (primitiveRoots ℓ Cover(ℓ, R)) := Classical.decEq _

/-- Projection to the component indexed by a primitive root. -/
def cyclotomicCoverComponent (h : IsUnit (ℓ : R)) (a : primitiveRoots ℓ Cover(ℓ, R)) : CoverSquare(ℓ, R) →+* Cover(ℓ, R) :=
  (Pi.evalRingHom (fun _ : primitiveRoots ℓ Cover(ℓ, R) => Cover(ℓ, R)) a).comp
    (cyclotomicCoverSelfSplit ℓ R h).toRingEquiv.toRingHom

theorem cyclotomicCoverComponent_apply (h : IsUnit (ℓ : R))
    (a : primitiveRoots ℓ Cover(ℓ, R)) (x : CoverSquare(ℓ, R)) :
    cyclotomicCoverComponent ℓ R h a x = cyclotomicCoverSelfSplit ℓ R h x a := rfl

/-- All component values together detect equality in the actual self-base change. -/
theorem cyclotomicCoverComponent_ext (h : IsUnit (ℓ : R)) {x y : CoverSquare(ℓ, R)}
    (hxy : ∀ a, cyclotomicCoverComponent ℓ R h a x =
      cyclotomicCoverComponent ℓ R h a y) : x = y :=
  (cyclotomicCoverSelfSplit ℓ R h).injective (funext hxy)

theorem cyclotomicCoverComponent_eq_iff (h : IsUnit (ℓ : R)) (x y : CoverSquare(ℓ, R)) :
    x = y ↔ ∀ a, cyclotomicCoverComponent ℓ R h a x =
      cyclotomicCoverComponent ℓ R h a y := by
  constructor
  · intro hxy a
    rw [hxy]
  · exact cyclotomicCoverComponent_ext ℓ R h

theorem cyclotomicCoverComponent_eq_zero_iff (h : IsUnit (ℓ : R)) (x : CoverSquare(ℓ, R)) :
    x = 0 ↔ ∀ a, cyclotomicCoverComponent ℓ R h a x = 0 := by
  simpa only [map_zero] using cyclotomicCoverComponent_eq_iff ℓ R h x 0

/-- Coefficients from the first factor are constant on the components. -/
@[simp]
theorem cyclotomicCoverComponent_algebraMap (h : IsUnit (ℓ : R))
    (a : primitiveRoots ℓ Cover(ℓ, R)) (x : Cover(ℓ, R)) :
    cyclotomicCoverComponent ℓ R h a (algebraMap Cover(ℓ, R) CoverSquare(ℓ, R) x) = x := by
  exact congrFun ((cyclotomicCoverSelfSplit ℓ R h).commutes x) a

/-- The root in the second factor is evaluated at the component's root. -/
@[simp]
theorem cyclotomicCoverComponent_root (h : IsUnit (ℓ : R))
    (a : primitiveRoots ℓ Cover(ℓ, R)) :
    cyclotomicCoverComponent ℓ R h a
      (1 ⊗ₜ[R] AdjoinRoot.root (cyclotomic ℓ R)) = a.val :=
  cyclotomicCoverSelfSplit_root ℓ R h a

/-- Each coordinate projection has the first-factor coefficient map as a section. -/
theorem cyclotomicCoverComponent_surjective (h : IsUnit (ℓ : R))
    (a : primitiveRoots ℓ Cover(ℓ, R)) :
    Function.Surjective (cyclotomicCoverComponent ℓ R h a) := by
  intro x
  exact ⟨algebraMap Cover(ℓ, R) CoverSquare(ℓ, R) x, cyclotomicCoverComponent_algebraMap ℓ R h a x⟩

/-- Recover an element from any prescribed table of component values. -/
def cyclotomicCoverFromCoordinates (h : IsUnit (ℓ : R))
    (values : primitiveRoots ℓ Cover(ℓ, R) → Cover(ℓ, R)) : CoverSquare(ℓ, R) :=
  (cyclotomicCoverSelfSplit ℓ R h).symm values

@[simp]
theorem cyclotomicCoverComponent_fromCoordinates (h : IsUnit (ℓ : R))
    (values : primitiveRoots ℓ Cover(ℓ, R) → Cover(ℓ, R)) (a : primitiveRoots ℓ Cover(ℓ, R)) :
    cyclotomicCoverComponent ℓ R h a
      (cyclotomicCoverFromCoordinates ℓ R h values) = values a := by
  exact congrFun ((cyclotomicCoverSelfSplit ℓ R h).apply_symm_apply values) a

@[simp]
theorem cyclotomicCoverFromCoordinates_components (h : IsUnit (ℓ : R)) (x : CoverSquare(ℓ, R)) :
    cyclotomicCoverFromCoordinates ℓ R h
      (fun a => cyclotomicCoverComponent ℓ R h a x) = x :=
  (cyclotomicCoverSelfSplit ℓ R h).symm_apply_apply x

theorem cyclotomicCoverFromCoordinates_roots (h : IsUnit (ℓ : R)) :
    cyclotomicCoverFromCoordinates ℓ R h (fun a : primitiveRoots ℓ Cover(ℓ, R) => a.val) =
      (1 ⊗ₜ[R] AdjoinRoot.root (cyclotomic ℓ R)) := by
  apply cyclotomicCoverComponent_ext ℓ R h
  intro a
  rw [cyclotomicCoverComponent_fromCoordinates, cyclotomicCoverComponent_root]

/-- The element which is 1 at component `a` and 0 at every other component. -/
def cyclotomicCoverIdempotent (h : IsUnit (ℓ : R)) (a : primitiveRoots ℓ Cover(ℓ, R)) : CoverSquare(ℓ, R) := by
  classical
  exact cyclotomicCoverFromCoordinates ℓ R h (fun b => if b = a then 1 else 0)

@[simp]
theorem cyclotomicCoverComponent_idempotent (h : IsUnit (ℓ : R))
    (a b : primitiveRoots ℓ Cover(ℓ, R)) :
    cyclotomicCoverComponent ℓ R h b (cyclotomicCoverIdempotent ℓ R h a) =
      if b = a then 1 else 0 := by
  classical
  exact cyclotomicCoverComponent_fromCoordinates ℓ R h _ b

theorem cyclotomicCoverIdempotent_mul_self (h : IsUnit (ℓ : R))
    (a : primitiveRoots ℓ Cover(ℓ, R)) :
    cyclotomicCoverIdempotent ℓ R h a * cyclotomicCoverIdempotent ℓ R h a =
      cyclotomicCoverIdempotent ℓ R h a := by
  classical
  apply cyclotomicCoverComponent_ext ℓ R h
  intro b
  by_cases hba : b = a <;>
    simp [map_mul, cyclotomicCoverComponent_idempotent, hba]

theorem cyclotomicCoverIdempotent_mul_eq_zero (h : IsUnit (ℓ : R))
    (a b : primitiveRoots ℓ Cover(ℓ, R)) (hab : a ≠ b) :
    cyclotomicCoverIdempotent ℓ R h a * cyclotomicCoverIdempotent ℓ R h b = 0 := by
  classical
  apply cyclotomicCoverComponent_ext ℓ R h
  intro c
  by_cases hca : c = a
  · subst c
    simp [map_mul, cyclotomicCoverComponent_idempotent, hab]
  · simp [map_mul, cyclotomicCoverComponent_idempotent, hca]

theorem cyclotomicCoverIdempotent_ne_zero (h : IsUnit (ℓ : R))
    (a : primitiveRoots ℓ Cover(ℓ, R)) : cyclotomicCoverIdempotent ℓ R h a ≠ 0 := by
  classical
  intro ha
  have hz := congrArg (cyclotomicCoverComponent ℓ R h a) ha
  have h10 : (1 : Cover(ℓ, R)) = 0 := by simpa using hz
  exact one_ne_zero h10

theorem cyclotomicCoverIdempotent_sum (h : IsUnit (ℓ : R)) :
    (∑ a : primitiveRoots ℓ Cover(ℓ, R), cyclotomicCoverIdempotent ℓ R h a) = 1 := by
  classical
  apply cyclotomicCoverComponent_ext ℓ R h
  intro b
  simp [map_sum, cyclotomicCoverComponent_idempotent]

/-- Orthogonal components reconstruct every element, with actual algebra coefficients. -/
theorem cyclotomicCover_coordinate_decomposition (h : IsUnit (ℓ : R)) (x : CoverSquare(ℓ, R)) :
    (∑ a : primitiveRoots ℓ Cover(ℓ, R),
      algebraMap Cover(ℓ, R) CoverSquare(ℓ, R) (cyclotomicCoverComponent ℓ R h a x) *
        cyclotomicCoverIdempotent ℓ R h a) = x := by
  classical
  apply cyclotomicCoverComponent_ext ℓ R h
  intro b
  simp [map_sum, map_mul, mul_ite, cyclotomicCoverComponent_idempotent]
  exact cyclotomicCoverComponent_algebraMap ℓ R h b (cyclotomicCoverComponent ℓ R h b x)

#print axioms cyclotomicCoverComponent_ext
#print axioms cyclotomicCoverComponent_algebraMap
#print axioms cyclotomicCoverComponent_surjective
#print axioms cyclotomicCoverFromCoordinates_roots
#print axioms cyclotomicCoverIdempotent_mul_self
#print axioms cyclotomicCoverIdempotent_mul_eq_zero
#print axioms cyclotomicCoverIdempotent_ne_zero
#print axioms cyclotomicCoverIdempotent_sum
#print axioms cyclotomicCover_coordinate_decomposition

end

end K124
