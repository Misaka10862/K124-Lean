import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Coordinates for nonnegative Tate tensor powers

Target: Lean 4.33.1; Mathlib
  0df444a360eaa60ab8c11dca51a86af692955474.

Status: source/API review only. This file has NOT been compiled. No Lean
installation, Lean execution, or external proof checking was performed.
The file is independent of all other files supplied in the conversation.

## Conventions and interfaces

* `R` is a commutative ring; `M` is an additive commutative group and an
  `R`-module. Both carriers use the same universe, as in Mathlib's monoidal
  `ModuleCat R` instance. No field, nontriviality, finiteness, characteristic,
  invertibility of the scalar, or group action is assumed.
* `powerObj` bundles the ACTUAL recursive tensor modules, not a replacement
  whose underlying type is always `R`. Its carrier `T R M m` satisfies
  definitionally `T 0 = R` and `T (m+1) = T m tensor_R M`. The parentheses
  are left-associated, starting with the genuine unit object `R`.
* For `e : M equiv_lin[R] R`, `coords e m` is a linear equivalence. At a
  successor, first apply `TensorProduct.congr (coords e m) e`, then the
  left unitor `TensorProduct.lid R R`. Consequently the coordinate formula
  is `coords e (m+1) (t tensor x) = coords e m t * e x`, in that order.
* `tensorAction f` is defined independently of `e`, `a`, and the scalar
  action hypothesis. Its zero component is the identity on `R`; its
  successor is `TensorProduct.map (tensorAction f m) f`.
* `coords_tensorAction` proves the action formula for EVERY tensor, using
  induction on the exponent and the actual tensor-product induction
  principle. The scalar formula is a conclusion, not a definition or an
  additional hypothesis at higher tensor powers.
* `coords_comp_tensorAction` is equality of linear maps; the conjugated
  formula is `conjugated_tensorAction`. `coords_tensorAction_63` and
  `conjugated_tensorAction_63` specialize these to weight 63.
* `generator e m` is the inverse image of 1. `generator_succ` records the
  precise ordered tensor generator. It is useful for a future choice of
  primitive-root generator in a one-dimensional `ZMod ell`-module.

All weights in this file are natural numbers. Negative Tate twists,
semilinear coefficient actions, construction of a roots-of-unity module,
and etale/Galois comparisons are outside its scope.

## Pinned public API references (one-based source lines)

Base URL:
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/

* Mathlib/Algebra/Category/ModuleCat/Basic.lean, lines 50-71:
  `ModuleCat`, its carrier instances, and `ModuleCat.of`.
* Mathlib/Algebra/Category/ModuleCat/Monoidal/Basic.lean, lines 272-281:
  the tensor object is `of R (TensorProduct R M N)` and the unit is `of R R`.
* Mathlib/LinearAlgebra/TensorProduct/Map.lean, lines 50-59, 100-105,
  121-128, 224-235: `map`, `map_tmul`, `map_comp`, `map_id`, `congr`,
  `congr_tmul`.
* Mathlib/LinearAlgebra/TensorProduct/Associator.lean, lines 35-52:
  `TensorProduct.lid` and `lid_tmul`.
* Mathlib/LinearAlgebra/TensorProduct/Defs.lean, lines 116-124:
  `TensorProduct.induction_on` (zero, pure tensors, addition).
* Mathlib/Algebra/Module/Equiv/Defs.lean, lines 313-325, 464-465:
  linear-equivalence composition, inverse evaluation, and scalar evaluation.

The single import above publicly imports the tensor map, congruence,
unitors, and the bundled-module instances used below. Definitional
reduction of the bundled recursion and elaboration of these proofs remain
subject to an actual compilation check in the pinned project.
-/

namespace TateTensorPowerCoordinates

universe u

open scoped TensorProduct

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

/-- The actual left-recursive tensor power, bundled to retain its module
instances during dependent recursion. The zero term is the monoidal unit. -/
noncomputable abbrev powerObj (m : ℕ) : ModuleCat.{u} R :=
  Nat.rec (motive := fun _ => ModuleCat.{u} R)
    (ModuleCat.of R R)
    (fun _ N => ModuleCat.of R (N ⊗[R] M)) m

/-- The carrier of the recursive tensor power. -/
abbrev T (m : ℕ) : Type u := (powerObj R M m : Type u)

/-- No type transport is needed at degree zero. -/
theorem T_zero : T R M 0 = R := rfl

/-- No associator or type transport is hidden in the successor convention. -/
theorem T_succ (m : ℕ) : T R M (m + 1) = (T R M m ⊗[R] M) := rfl

variable {R M}

/-- Coordinates obtained from the given rank-one trivialization.
The ordered composition is `(coords_m tensor e)` followed by multiplication
`R tensor_R R equiv_lin R`, namely the left unitor. -/
noncomputable def coords (e : M ≃ₗ[R] R) (m : ℕ) : T R M m ≃ₗ[R] R :=
  Nat.rec (motive := fun k => T R M k ≃ₗ[R] R)
    (LinearEquiv.refl R R)
    (fun _ c => (TensorProduct.congr c e).trans (TensorProduct.lid R R)) m

@[simp]
theorem coords_zero (e : M ≃ₗ[R] R) :
    coords e 0 = LinearEquiv.refl R R := rfl

@[simp]
theorem coords_zero_apply (e : M ≃ₗ[R] R) (r : R) :
    coords e 0 r = r := rfl

/-- This is the actual recursive definition, not just a formula on generators. -/
theorem coords_succ (e : M ≃ₗ[R] R) (m : ℕ) :
    coords e (m + 1) =
      (TensorProduct.congr (coords e m) e).trans (TensorProduct.lid R R) := rfl

@[simp]
theorem coords_succ_tmul (e : M ≃ₗ[R] R) (m : ℕ)
    (t : T R M m) (x : M) :
    coords e (m + 1) (t ⊗ₜ[R] x) = coords e m t * e x := by
  change (TensorProduct.lid R R)
      (TensorProduct.congr (coords e m) e (t ⊗ₜ[R] x)) =
    coords e m t * e x
  simp only [TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]

/-- Recursive action of an arbitrary linear endomorphism. The degree-zero
map is always the identity, including when `f = 0`. -/
noncomputable def tensorAction (f : M →ₗ[R] M) (m : ℕ) :
    T R M m →ₗ[R] T R M m :=
  Nat.rec (motive := fun k => T R M k →ₗ[R] T R M k)
    (LinearMap.id : R →ₗ[R] R)
    (fun _ F => TensorProduct.map F f) m

@[simp]
theorem tensorAction_zero (f : M →ₗ[R] M) :
    tensorAction f 0 = (LinearMap.id : R →ₗ[R] R) := rfl

@[simp]
theorem tensorAction_zero_apply (f : M →ₗ[R] M) (r : R) :
    tensorAction f 0 r = r := rfl

theorem tensorAction_succ (f : M →ₗ[R] M) (m : ℕ) :
    tensorAction f (m + 1) = TensorProduct.map (tensorAction f m) f := rfl

@[simp]
theorem tensorAction_succ_tmul (f : M →ₗ[R] M) (m : ℕ)
    (t : T R M m) (x : M) :
    tensorAction f (m + 1) (t ⊗ₜ[R] x) =
      tensorAction f m t ⊗ₜ[R] f x := rfl

/-- The tensor action preserves the identity endomorphism in every degree. -/
@[simp]
theorem tensorAction_id (m : ℕ) :
    tensorAction (LinearMap.id : M →ₗ[R] M) m =
      (LinearMap.id : T R M m →ₗ[R] T R M m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change TensorProduct.map
        (tensorAction (LinearMap.id : M →ₗ[R] M) m)
        (LinearMap.id : M →ₗ[R] M) = LinearMap.id
      rw [ih]
      exact TensorProduct.map_id

/-- Composition order is preserved: `(g.comp f)(x) = g (f x)`.
This can be used later to construct a genuine group or monoid action. -/
theorem tensorAction_comp (g f : M →ₗ[R] M) (m : ℕ) :
    tensorAction (g.comp f) m =
      (tensorAction g m).comp (tensorAction f m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change TensorProduct.map (tensorAction (g.comp f) m) (g.comp f) =
        (TensorProduct.map (tensorAction g m) g).comp
          (TensorProduct.map (tensorAction f m) f)
      rw [ih]
      exact TensorProduct.map_comp (tensorAction g m) g (tensorAction f m) f

/-- The central scalar-action formula for all tensors, not just pure tensors.
Its sole scalar-action hypothesis is the degree-one equation on `M`. -/
theorem coords_tensorAction (e : M ≃ₗ[R] R) (f : M →ₗ[R] M) (a : R)
    (hf : ∀ x : M, e (f x) = a * e x) :
    ∀ (m : ℕ) (t : T R M m),
      coords e m (tensorAction f m t) = a ^ m * coords e m t := by
  intro m
  induction m with
  | zero =>
      intro t
      change (t : R) = a ^ 0 * (t : R)
      simp only [pow_zero, one_mul]
  | succ m ih =>
      intro t
      refine TensorProduct.induction_on t ?_ ?_ ?_
      · simp only [map_zero, mul_zero]
      · intro s x
        rw [tensorAction_succ_tmul, coords_succ_tmul, ih, hf,
          coords_succ_tmul, pow_succ]
        simp only [mul_assoc, mul_left_comm, mul_comm]
      · intro s t hs ht
        simp only [map_add, hs, ht, mul_add]

/-- Equality of linear maps expressing the coordinate intertwining property. -/
theorem coords_comp_tensorAction (e : M ≃ₗ[R] R) (f : M →ₗ[R] M) (a : R)
    (hf : ∀ x : M, e (f x) = a * e x) (m : ℕ) :
    (coords e m).toLinearMap.comp (tensorAction f m) =
      (a ^ m) • (coords e m).toLinearMap := by
  apply LinearMap.ext
  intro t
  change coords e m (tensorAction f m t) = a ^ m * coords e m t
  exact coords_tensorAction e f a hf m t

/-- Transporting the action to `R` gives precisely multiplication by `a^m`.
The order is coordinates AFTER action AFTER inverse coordinates. -/
theorem conjugated_tensorAction (e : M ≃ₗ[R] R) (f : M →ₗ[R] M) (a : R)
    (hf : ∀ x : M, e (f x) = a * e x) (m : ℕ) :
    (coords e m).toLinearMap.comp
        ((tensorAction f m).comp (coords e m).symm.toLinearMap) =
      (a ^ m) • (LinearMap.id : R →ₗ[R] R) := by
  apply LinearMap.ext
  intro r
  change coords e m (tensorAction f m ((coords e m).symm r)) = a ^ m * r
  simpa only [LinearEquiv.apply_symm_apply] using
    coords_tensorAction e f a hf m ((coords e m).symm r)

/-- The same conclusion on the original tensor module. -/
theorem tensorAction_apply_eq_smul (e : M ≃ₗ[R] R) (f : M →ₗ[R] M) (a : R)
    (hf : ∀ x : M, e (f x) = a * e x) (m : ℕ) (t : T R M m) :
    tensorAction f m t = (a ^ m) • t := by
  apply (coords e m).injective
  simpa only [LinearEquiv.map_smul, smul_eq_mul] using
    coords_tensorAction e f a hf m t

/-- Equality of endomorphisms, before choosing coordinates on the output. -/
theorem tensorAction_eq_smul_id (e : M ≃ₗ[R] R) (f : M →ₗ[R] M) (a : R)
    (hf : ∀ x : M, e (f x) = a * e x) (m : ℕ) :
    tensorAction f m =
      (a ^ m) • (LinearMap.id : T R M m →ₗ[R] T R M m) := by
  apply LinearMap.ext
  intro t
  change tensorAction f m t = (a ^ m) • t
  exact tensorAction_apply_eq_smul e f a hf m t

/-- The chosen tensor generator, i.e. the inverse image of the scalar `1`. -/
noncomputable def generator (e : M ≃ₗ[R] R) (m : ℕ) : T R M m :=
  (coords e m).symm 1

@[simp]
theorem coords_generator (e : M ≃ₗ[R] R) (m : ℕ) :
    coords e m (generator e m) = 1 :=
  (coords e m).apply_symm_apply 1

@[simp]
theorem generator_zero (e : M ≃ₗ[R] R) : generator e 0 = (1 : R) := rfl

/-- The new copy of the degree-one generator is appended on the RIGHT. -/
theorem generator_succ (e : M ≃ₗ[R] R) (m : ℕ) :
    generator e (m + 1) = generator e m ⊗ₜ[R] e.symm 1 := by
  apply (coords e (m + 1)).injective
  rw [coords_generator]
  symm
  calc
    coords e (m + 1) (generator e m ⊗ₜ[R] e.symm 1) =
      coords e m (generator e m) * e (e.symm 1) :=
        coords_succ_tmul e m (generator e m) (e.symm 1)
    _ = 1 := by simp only [coords_generator, LinearEquiv.apply_symm_apply, one_mul]

/-- Every vector is its coordinate times the chosen generator. -/
theorem eq_coords_smul_generator (e : M ≃ₗ[R] R) (m : ℕ) (t : T R M m) :
    t = coords e m t • generator e m := by
  apply (coords e m).injective
  simp only [LinearEquiv.map_smul, coords_generator, smul_eq_mul, mul_one]

/-- Weight 63, stated without unfolding a 63-fold tensor expression. -/
theorem coords_tensorAction_63 (e : M ≃ₗ[R] R) (f : M →ₗ[R] M) (a : R)
    (hf : ∀ x : M, e (f x) = a * e x) (t : T R M 63) :
    coords e 63 (tensorAction f 63 t) = a ^ 63 * coords e 63 t :=
  coords_tensorAction e f a hf 63 t

/-- Weight-63 equality of transported endomorphisms of the coefficient ring. -/
theorem conjugated_tensorAction_63 (e : M ≃ₗ[R] R) (f : M →ₗ[R] M) (a : R)
    (hf : ∀ x : M, e (f x) = a * e x) :
    (coords e 63).toLinearMap.comp
        ((tensorAction f 63).comp (coords e 63).symm.toLinearMap) =
      (a ^ 63) • (LinearMap.id : R →ₗ[R] R) :=
  conjugated_tensorAction e f a hf 63

/-- Weight 63 on the original module, including its chosen tensor generator. -/
theorem tensorAction_63_eq_smul (e : M ≃ₗ[R] R) (f : M →ₗ[R] M) (a : R)
    (hf : ∀ x : M, e (f x) = a * e x) (t : T R M 63) :
    tensorAction f 63 t = (a ^ 63) • t :=
  tensorAction_apply_eq_smul e f a hf 63 t

#print axioms coords
#print axioms coords_tensorAction_63
#print axioms conjugated_tensorAction_63

end TateTensorPowerCoordinates
