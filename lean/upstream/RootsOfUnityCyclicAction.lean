import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags

/-!
# Coordinates and the forward action on actual roots of unity

Target: Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

STATUS: proof scripts prepared by inspection of the pinned public sources;
NOT COMPILED. No Lean installation, invocation, or external proof service was used.
This file is independent of all earlier generated files.

## Object, scalars, and direction

The object is Mathlib's `Additive (rootsOfUnity n S)`, not a replacement group.
Its addition is multiplication of roots of unity. The instance `rootsZModModule`
is the canonical `AddCommGroup.zmodModule` obtained from the proved equation
`n • x = 0`; it is independent of a primitive root and is not transported via
coordinates. The instance and `action` actually make sense for every `n`.
The coordinate equivalences require `[NeZero n]`, equivalent to `0 < n` here.
From `hn : 0 < n`, install `letI : NeZero n := ⟨Nat.ne_of_gt hn⟩`.

For `ζ : Sˣ`, `hζ : IsPrimitiveRoot ζ n`, and `k : ℕ`:

* `generator hζ : rootsOfUnity n S` has underlying unit `ζ`.
* `coords hζ (Additive.ofMul (generator hζ ^ k)) = (k : ZMod n)`.
* `(coords hζ).symm (k : ZMod n) = Additive.ofMul (generator hζ ^ k)`.

`action n σ` is obtained from the real `restrictRootsOfUnity σ n` by
`MonoidHom.toAdditive` and `AddMonoidHom.toZModLinearMap`. Its underlying action
is `u ↦ σ(u)`, NOT `σ.symm`. Thus `σ ζ = ζ ^ a` gives multiplication by `a`,
NOT its inverse. The degree-one result `degreeOne` has exactly the form needed
as the `hf` argument of `TateTensorPowerCoordinates.coords_tensorAction`, with
`e := coords hζ`, `f := action n σ`, and scalar `(a : ZMod n)`.
No tensor-product or cohomology file is imported here.

`coordsOfElement` and `degreeOneOfElement` provide the entry point with `ζ : S`.
No assumption `IsUnit (n : S)`, primality of `n`, or `1 < n` is used. The case
`n = 1` is included: both sides are singleton modules and `ZMod 1` is the zero
ring. This is a free rank-one coordinate presentation over `ZMod n`, not a
claim that `ZMod n` is a field.

## Public sources checked at the pinned commit

All line numbers below refer to this commit, not to current Mathlib HEAD.

* `Mathlib/RingTheory/RootsOfUnity/Basic.lean`, lines 50--59, 80--92, 102,
  129--158: `rootsOfUnity`, `rootsOfUnity.coe_injective`,
  `rootsOfUnity.mkOfPowEq`, the singleton case, `restrictRootsOfUnity`, and
  `MulEquiv.restrictRootsOfUnity`.
* `Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean`, lines 59--63,
  113--156, 176--186, 260--280, 411--470:
  `IsPrimitiveRoot.toRootsOfUnity`, `isUnit_unit`, `pow_iff_coprime`,
  `map_of_injective`, `zmodEquivZPowers`, its natural-cast formula, `zpowers_eq`.
  The last identification uses the integral-domain hypothesis.
* `Mathlib/Algebra/Module/ZMod.lean`, lines 23--45, 58--60, 69--80:
  `AddCommGroup.zmodModule`, `ZMod.map_smul`, `AddMonoidHom.toZModLinearMap`.
* `Mathlib/Algebra/Module/Equiv/Basic.lean`, lines 203--215:
  `AddEquiv.toLinearEquiv` and its underlying-function formulas.
* `Mathlib/Algebra/Group/Subgroup/Map.lean`, lines 475--489:
  `MulEquiv.subgroupCongr` and its identity-on-underlying-elements formula.
* `Mathlib/Algebra/Group/Equiv/TypeTags.lean`, lines 36--51:
  `MulEquiv.toAdditive`.
* `Mathlib/Data/ZMod/Basic.lean`, lines 187--197, 741--746:
  `ZMod.natCast_zmod_val`, `ZMod.natCast_zmod_surjective`,
  `ZMod.isUnit_iff_coprime`.

Source URL prefix:
https://raw.githubusercontent.com/leanprover-community/mathlib4/0df444a360eaa60ab8c11dca51a86af692955474/

The remaining verification obligation is actual elaboration and kernel checking
of this file under the pinned toolchain, including the subtype/type-tag coercions
and linear-equivalence structure updates. No compilation result is asserted.
-/

noncomputable section

namespace RootsOfUnityCyclicAction

variable {S : Type*} [CommRing S]

/-! ## The intrinsic `ZMod n`-module, independent of a generator -/

/-- Every element of the actual group of `n`th roots is annihilated by `n`
after changing multiplicative notation to additive notation. -/
theorem nsmul_eq_zero (n : ℕ) (x : Additive (rootsOfUnity n S)) :
    n • x = 0 := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change (x.toMul : Sˣ) ^ n = 1
  exact x.toMul.property

/-- The standard module structure on an abelian group annihilated by `n`.
It is defined directly from the roots' order condition, with no primitive root. -/
instance rootsZModModule (n : ℕ) :
    Module (ZMod n) (Additive (rootsOfUnity n S)) :=
  AddCommGroup.zmodModule (nsmul_eq_zero (S := S) n)

/-! ## The standard forward action, before choosing any coordinates -/

/-- Restrict the forward ring automorphism to roots, then linearize its
additive form using the existing `ZMod` linearization interface. -/
def action (n : ℕ) (σ : S ≃+* S) :
    Additive (rootsOfUnity n S) →ₗ[ZMod n] Additive (rootsOfUnity n S) :=
  (restrictRootsOfUnity σ n).toAdditive.toZModLinearMap n

@[simp]
theorem action_apply (n : ℕ) (σ : S ≃+* S)
    (x : Additive (rootsOfUnity n S)) :
    action n σ x = Additive.ofMul (restrictRootsOfUnity σ n x.toMul) :=
  rfl

/-- This pins down the direction on the actual element of `S`. -/
@[simp]
theorem action_coe (n : ℕ) (σ : S ≃+* S)
    (x : Additive (rootsOfUnity n S)) :
    (((action n σ x).toMul : Sˣ) : S) = σ ((x.toMul : Sˣ) : S) :=
  rfl

/-- The same action as a linear equivalence; its inverse is induced by `σ.symm`. -/
def actionEquiv (n : ℕ) (σ : S ≃+* S) :
    Additive (rootsOfUnity n S) ≃ₗ[ZMod n] Additive (rootsOfUnity n S) :=
  ((σ.toMulEquiv.restrictRootsOfUnity n).toAdditive).toLinearEquiv
    (ZMod.map_smul ((σ.toMulEquiv.restrictRootsOfUnity n).toAdditive))

@[simp]
theorem actionEquiv_apply (n : ℕ) (σ : S ≃+* S)
    (x : Additive (rootsOfUnity n S)) :
    actionEquiv n σ x = action n σ x := by
  apply Additive.toMul.injective
  apply rootsOfUnity.coe_injective
  rfl

@[simp]
theorem actionEquiv_toLinearMap (n : ℕ) (σ : S ≃+* S) :
    (actionEquiv n σ).toLinearMap = action n σ :=
  LinearMap.ext (actionEquiv_apply n σ)

/-- `σ.trans τ` means first `σ`, then `τ`; the action has exactly this order. -/
theorem action_trans (n : ℕ) (σ τ : S ≃+* S) :
    action n (σ.trans τ) = (action n τ).comp (action n σ) := by
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply rootsOfUnity.coe_injective
  rfl

@[simp]
theorem action_refl (n : ℕ) :
    action n (RingEquiv.refl S) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply rootsOfUnity.coe_injective
  rfl

@[simp]
theorem action_symm_action (n : ℕ) (σ : S ≃+* S)
    (x : Additive (rootsOfUnity n S)) :
    action n σ.symm (action n σ x) = x := by
  apply Additive.toMul.injective
  apply rootsOfUnity.coe_injective
  change σ.symm (σ ((x.toMul : Sˣ) : S)) = ((x.toMul : Sˣ) : S)
  exact σ.symm_apply_apply _

/-! ## Coordinates from a primitive unit -/

section PrimitiveUnit

variable [IsDomain S] {n : ℕ} [NeZero n]
variable {ζ : Sˣ} (hζ : IsPrimitiveRoot ζ n)

/-- The named root, as an element of Mathlib's actual subgroup. -/
def generator : rootsOfUnity n S :=
  ⟨ζ, hζ.pow_eq_one⟩

@[simp]
theorem generator_coe : (generator hζ : Sˣ) = ζ :=
  rfl

/-- Exponentiation, first into `zpowers ζ`, then along the library equality
`zpowers ζ = rootsOfUnity n S`. -/
def exponentAddEquiv : ZMod n ≃+ Additive (rootsOfUnity n S) :=
  hζ.zmodEquivZPowers.trans
    (MulEquiv.subgroupCongr hζ.zpowers_eq).toAdditive

@[simp]
theorem exponentAddEquiv_natCast (k : ℕ) :
    exponentAddEquiv hζ (k : ZMod n) =
      Additive.ofMul (generator hζ ^ k) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change ((hζ.zmodEquivZPowers (k : ZMod n)).toMul : Sˣ) = ζ ^ k
  rw [hζ.zmodEquivZPowers_apply_coe_nat]
  rfl

/-- Additive homomorphisms between `ZMod n`-modules are `ZMod n`-linear. -/
def exponentLinearEquiv : ZMod n ≃ₗ[ZMod n] Additive (rootsOfUnity n S) :=
  (exponentAddEquiv hζ).toLinearEquiv (ZMod.map_smul (exponentAddEquiv hζ))

/-- The desired coordinate equivalence, with forward direction roots to exponents. -/
def coords : Additive (rootsOfUnity n S) ≃ₗ[ZMod n] ZMod n :=
  (exponentLinearEquiv hζ).symm

/-- The inverse coordinate map at any natural residue class, not just `k < n`. -/
@[simp]
theorem coords_symm_natCast (k : ℕ) :
    (coords hζ).symm (k : ZMod n) = Additive.ofMul (generator hζ ^ k) := by
  change exponentAddEquiv hζ (k : ZMod n) = _
  exact exponentAddEquiv_natCast hζ k

/-- The generator's `k`th multiplicative power has coordinate `k mod n`. -/
@[simp]
theorem coords_pow (k : ℕ) :
    coords hζ (Additive.ofMul (generator hζ ^ k)) = (k : ZMod n) := by
  rw [← coords_symm_natCast hζ k, LinearEquiv.apply_symm_apply]

@[simp]
theorem coords_generator : coords hζ (Additive.ofMul (generator hζ)) = 1 := by
  simpa only [pow_one, Nat.cast_one] using coords_pow hζ 1

/-- Multiplicative identity is additive zero; it has coordinate zero. -/
@[simp]
theorem coords_one :
    coords hζ (Additive.ofMul (1 : rootsOfUnity n S)) = 0 :=
  (coords hζ).map_zero

/-- Explicit inverse using the least nonnegative representative. -/
theorem coords_symm_val (r : ZMod n) :
    (coords hζ).symm r = Additive.ofMul (generator hζ ^ r.val) := by
  calc
    (coords hζ).symm r = (coords hζ).symm (r.val : ZMod n) :=
      congrArg (coords hζ).symm (ZMod.natCast_zmod_val r).symm
    _ = _ := coords_symm_natCast hζ r.val

/-- Every actual root is reconstructed from its coordinate. -/
theorem reconstruct (x : Additive (rootsOfUnity n S)) :
    Additive.ofMul (generator hζ ^ (coords hζ x).val) = x := by
  rw [← coords_symm_val hζ, LinearEquiv.symm_apply_apply]

/-- Forward action on all powers. The hypothesis is an equality in `S`. -/
theorem action_pow (σ : S ≃+* S) (a : ℕ)
    (hσ : σ (ζ : S) = (ζ : S) ^ a) (k : ℕ) :
    action n σ (Additive.ofMul (generator hζ ^ k)) =
      Additive.ofMul (generator hζ ^ (a * k)) := by
  apply Additive.toMul.injective
  apply rootsOfUnity.coe_injective
  change σ ((ζ : S) ^ k) = (ζ : S) ^ (a * k)
  rw [map_pow, hσ, pow_mul]

/-- Weight-one coordinate formula, proved from the real action and the power formulas. -/
theorem coords_action (σ : S ≃+* S) (a : ℕ)
    (hσ : σ (ζ : S) = (ζ : S) ^ a)
    (x : Additive (rootsOfUnity n S)) :
    coords hζ (action n σ x) = (a : ZMod n) * coords hζ x := by
  obtain ⟨r, rfl⟩ := (coords hζ).symm.surjective x
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective r
  simp only [coords_symm_natCast, action_pow hζ σ a hσ, coords_pow, Nat.cast_mul]

/-- Exact `hf`-shaped interface for the earlier tensor-power module.
No higher tensor-action formula is assumed or imported. -/
theorem degreeOne (σ : S ≃+* S) (a : ℕ)
    (hσ : σ (ζ : S) = (ζ : S) ^ a) :
    ∀ x : Additive (rootsOfUnity n S),
      coords hζ (action n σ x) = (a : ZMod n) * coords hζ x :=
  coords_action hζ σ a hσ

/-- Direct interface when the cyclotomic exponent is already a residue class.
The exponent on the ring element is explicitly its natural representative. -/
theorem degreeOne_modular (σ : S ≃+* S) (a : ZMod n)
    (hσ : σ (ζ : S) = (ζ : S) ^ a.val) :
    ∀ x : Additive (rootsOfUnity n S),
      coords hζ (action n σ x) = a * coords hζ x := by
  simpa only [ZMod.natCast_zmod_val] using degreeOne hζ σ a.val hσ

include hζ in
/-- The same assertion before applying coordinates, using the intrinsic scalar action. -/
theorem action_eq_smul (σ : S ≃+* S) (a : ℕ)
    (hσ : σ (ζ : S) = (ζ : S) ^ a)
    (x : Additive (rootsOfUnity n S)) :
    action n σ x = (a : ZMod n) • x := by
  apply (coords hζ).injective
  simpa only [LinearEquiv.map_smul, smul_eq_mul] using coords_action hζ σ a hσ x

/-- A units-valued version of the automorphism hypothesis. -/
theorem degreeOne_of_units (σ : S ≃+* S) (a : ℕ)
    (hσ : Units.map σ.toMonoidHom ζ = ζ ^ a) :
    ∀ x : Additive (rootsOfUnity n S),
      coords hζ (action n σ x) = (a : ZMod n) * coords hζ x := by
  apply degreeOne hζ σ a
  exact congrArg (fun u : Sˣ => (u : S)) hσ

include hζ in
/-- The exponent of a ring automorphism is necessarily coprime to `n`.
This is a consequence, not an additional assumption, and includes `n = 1`. -/
theorem exponent_coprime (σ : S ≃+* S) (a : ℕ)
    (hσ : σ (ζ : S) = (ζ : S) ^ a) : a.Coprime n := by
  have hprim : IsPrimitiveRoot (ζ : S) n := IsPrimitiveRoot.coe_units_iff.mpr hζ
  have hmap : IsPrimitiveRoot (σ (ζ : S)) n :=
    hprim.map_of_injective (f := σ) σ.injective
  rw [hσ] at hmap
  exact (hprim.pow_iff_coprime (NeZero.pos n) a).mp hmap

include hζ in
/-- Thus the coordinate multiplier lies in `(ZMod n)ˣ`, if that interface is needed. -/
theorem exponent_isUnit (σ : S ≃+* S) (a : ℕ)
    (hσ : σ (ζ : S) = (ζ : S) ^ a) : IsUnit (a : ZMod n) :=
  (ZMod.isUnit_iff_coprime a n).mpr (exponent_coprime hζ σ a hσ)

end PrimitiveUnit

/-! ## Entry point for a primitive root given in the ring itself -/

section PrimitiveElement

variable [IsDomain S] {n : ℕ} [NeZero n]
variable {ζ : S} (hζ : IsPrimitiveRoot ζ n)

/-- The unit associated to a ring-valued primitive root. -/
def primitiveUnit : Sˣ :=
  (hζ.isUnit (NeZero.ne n)).unit

@[simp]
theorem primitiveUnit_val : (primitiveUnit hζ : S) = ζ :=
  (hζ.isUnit (NeZero.ne n)).unit_spec

theorem primitiveUnit_isPrimitive : IsPrimitiveRoot (primitiveUnit hζ) n :=
  hζ.isUnit_unit (NeZero.ne n)

/-- The units entry point and Mathlib's direct `toRootsOfUnity` give the same root. -/
@[simp]
theorem generator_primitiveUnit :
    generator (primitiveUnit_isPrimitive hζ) = hζ.toRootsOfUnity := by
  apply rootsOfUnity.coe_injective
  change (primitiveUnit hζ : S) = ζ
  exact primitiveUnit_val hζ

/-- Coordinates from `ζ : S` without requiring the caller to package a unit. -/
def coordsOfElement : Additive (rootsOfUnity n S) ≃ₗ[ZMod n] ZMod n :=
  coords (primitiveUnit_isPrimitive hζ)

@[simp]
theorem coordsOfElement_pow (k : ℕ) :
    coordsOfElement hζ (Additive.ofMul (hζ.toRootsOfUnity ^ k)) = (k : ZMod n) := by
  change coords (primitiveUnit_isPrimitive hζ)
    (Additive.ofMul (hζ.toRootsOfUnity ^ k)) = _
  rw [← generator_primitiveUnit hζ]
  exact coords_pow (primitiveUnit_isPrimitive hζ) k

@[simp]
theorem coordsOfElement_symm_natCast (k : ℕ) :
    (coordsOfElement hζ).symm (k : ZMod n) =
      Additive.ofMul (hζ.toRootsOfUnity ^ k) := by
  change (coords (primitiveUnit_isPrimitive hζ)).symm (k : ZMod n) = _
  rw [coords_symm_natCast, generator_primitiveUnit]

/-- Ring-valued primitive-root version of the degree-one tensor-action hypothesis. -/
theorem degreeOneOfElement (σ : S ≃+* S) (a : ℕ)
    (hσ : σ ζ = ζ ^ a) :
    ∀ x : Additive (rootsOfUnity n S),
      coordsOfElement hζ (action n σ x) = (a : ZMod n) * coordsOfElement hζ x := by
  change ∀ x : Additive (rootsOfUnity n S),
    coords (primitiveUnit_isPrimitive hζ) (action n σ x) =
      (a : ZMod n) * coords (primitiveUnit_isPrimitive hζ) x
  apply degreeOne (primitiveUnit_isPrimitive hζ) σ a
  simpa only [primitiveUnit_val] using hσ

/-- The ring-valued-root entry point with a residue-valued exponent. -/
theorem degreeOneOfElement_modular (σ : S ≃+* S) (a : ZMod n)
    (hσ : σ ζ = ζ ^ a.val) :
    ∀ x : Additive (rootsOfUnity n S),
      coordsOfElement hζ (action n σ x) = a * coordsOfElement hζ x := by
  simpa only [ZMod.natCast_zmod_val] using degreeOneOfElement hζ σ a.val hσ

end PrimitiveElement

/-! ## Explicit boundary case `n = 1` -/

/-- A primitive first root is the multiplicative identity. -/
theorem primitive_first_root {ζ : Sˣ} (hζ : IsPrimitiveRoot ζ 1) : ζ = 1 := by
  simpa only [pow_one] using hζ.pow_eq_one

/-- Both module elements and all residue classes are unique at `n = 1`. -/
theorem coords_at_one [IsDomain S] {ζ : Sˣ} (hζ : IsPrimitiveRoot ζ 1)
    (x : Additive (rootsOfUnity 1 S)) : coords hζ x = 0 :=
  Subsingleton.elim _ _

/-- Every ring automorphism acts as the identity on first roots. -/
theorem action_at_one (σ : S ≃+* S) (x : Additive (rootsOfUnity 1 S)) :
    action 1 σ x = x :=
  Subsingleton.elim _ _

/-- The positive-order input can be supplied as an ordinary hypothesis. -/
example [IsDomain S] {n : ℕ} (hn : 0 < n) {ζ : Sˣ}
    (hζ : IsPrimitiveRoot ζ n) :
    Additive (rootsOfUnity n S) ≃ₗ[ZMod n] ZMod n := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact coords hζ

#print axioms coords
#print axioms degreeOne
#print axioms action_at_one

end RootsOfUnityCyclicAction
