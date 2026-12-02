import EtaleKummerPolynomial
import CyclotomicEtaleCover
import CyclotomicLocalizedAlgebra
import CyclotomicUnitRootDifferences

/-!
# Cyclotomic cover: split self-base change

Continuation of the staged v511 source. Target: Lean 4.33.1 and Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474.

The original v511 run stopped while loading `EtaleKummerPolynomial.olean`.
The build includes that module before checking the split algebra.

Changes from v511:
* make the missing build prerequisite explicit;
* construct the localization domain instance directly, without relying on the
  private local instance in `CyclotomicLocalizedClassGroup`;
* remove that unnecessary class-group dependency.

These are actual AdjoinRoot and tensor-product algebras. This module asserts no
Quillen, Galois-cohomology, or global etale-cohomology comparison.
-/

namespace K124

open Algebra NumberField Polynomial
open scoped TensorProduct nonZeroDivisors

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable (ℓ : ℕ) [Fact ℓ.Prime]

section BaseChange

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

/-- Change the coefficients of the cyclotomic quotient along `R → S`. -/
def cyclotomicAdjoinRootChangeBase :
    S ⊗[R] AdjoinRoot (cyclotomic ℓ R) ≃ₐ[S] AdjoinRoot (cyclotomic ℓ S) := by
  let P := cyclotomic ℓ (S ⊗[R] R)
  let F : R →ₐ[R] S ⊗[R] R := Algebra.TensorProduct.includeRight
  let e : S ⊗[R] R ≃ₐ[S] S := Algebra.TensorProduct.rid R S S
  exact (AdjoinRoot.tensorAlgEquiv (cyclotomic ℓ R) P
      (Polynomial.map_cyclotomic ℓ F.toRingHom)).trans
    (AdjoinRoot.mapAlgEquiv e P (cyclotomic ℓ S)
      (Associated.of_eq (Polynomial.map_cyclotomic ℓ e.toRingHom)))

theorem cyclotomicAdjoinRootChangeBase_root :
    cyclotomicAdjoinRootChangeBase ℓ R S (1 ⊗ₜ[R] AdjoinRoot.root (cyclotomic ℓ R)) =
      AdjoinRoot.root (cyclotomic ℓ S) := by
  simp [cyclotomicAdjoinRootChangeBase]

end BaseChange

section Split

variable {S : Type} [CommRing S] [IsDomain S]

theorem primitiveRootDifference_isUnit {ζ : S} (hζ : IsPrimitiveRoot ζ ℓ)
    (hunit : IsUnit (ℓ : S)) (a b : primitiveRoots ℓ S) (hne : a ≠ b) :
    IsUnit (a.val - b.val) := by
  have hp : ℓ.Prime := Fact.out
  letI : NeZero ℓ := ⟨hp.ne_zero⟩
  obtain ⟨i, hi, hea⟩ := hζ.eq_pow_of_pow_eq_one
    (isPrimitiveRoot_of_mem_primitiveRoots a.property).pow_eq_one
  obtain ⟨j, hj, heb⟩ := hζ.eq_pow_of_pow_eq_one
    (isPrimitiveRoot_of_mem_primitiveRoots b.property).pow_eq_one
  have hij : (⟨i, hi⟩ : Fin ℓ) ≠ ⟨j, hj⟩ := by
    intro h
    apply hne
    apply Subtype.ext
    have heq : i = j := congrArg Fin.val h
    rw [← hea, ← heb, heq]
  rw [← hea, ← heb]
  exact CyclotomicUnitRootDifferences.root_differences_isUnit ζ hp.pos hζ.pow_eq_one
    (CyclotomicUnitRootDifferences.factorization ζ hp.pos hζ) hunit _ _ hij

/-- The factor corresponding to a primitive root is evaluation at that root. -/
def cyclotomicAdjoinRootSplit {ζ : S} (hζ : IsPrimitiveRoot ζ ℓ) (hunit : IsUnit (ℓ : S)) :
    AdjoinRoot (cyclotomic ℓ S) ≃ₐ[S] (primitiveRoots ℓ S → S) :=
  KummerRootSplitAlgebra.splitAlgEquiv (cyclotomic ℓ S) Subtype.val
    ((cyclotomic_eq_prod_X_sub_primitiveRoots hζ).trans (Finset.prod_coe_sort _ _).symm)
    (primitiveRootDifference_isUnit ℓ hζ hunit)

theorem cyclotomicAdjoinRootSplit_mk {ζ : S} (hζ : IsPrimitiveRoot ζ ℓ)
    (hunit : IsUnit (ℓ : S)) (p : S[X]) (a : primitiveRoots ℓ S) :
    cyclotomicAdjoinRootSplit ℓ hζ hunit (AdjoinRoot.mk (cyclotomic ℓ S) p) a =
      p.eval a.val := KummerRootSplitAlgebra.splitAlgEquiv_mk _ _ _ _ _ _

end Split

section SelfBaseChange

variable (R : Type) [CommRing R]

local notation "A(" n ", " base ")" => AdjoinRoot (cyclotomic n base)

variable [IsDomain (A(ℓ, R))]

theorem primeCyclotomicRoot_isPrimitive (h : IsUnit (ℓ : R)) :
    IsPrimitiveRoot (AdjoinRoot.root (cyclotomic ℓ R)) ℓ := by
  have hp : ℓ.Prime := Fact.out
  apply isPrimitiveRoot_of_mem_nthRootsFinset hp
  · exact (Polynomial.mem_nthRootsFinset hp.pos (1 : A(ℓ, R))).2
      (primeCyclotomicRoot_pow (R := R) ℓ)
  · intro he
    have hu := primeCyclotomicRoot_sub_one_isUnit (R := R) ℓ h
    rw [he, sub_self] at hu
    exact not_isUnit_zero hu

/-- The self-base change of the cover is a product indexed by its primitive roots. -/
def cyclotomicCoverSelfSplit (h : IsUnit (ℓ : R)) :
    A(ℓ, R) ⊗[R] A(ℓ, R) ≃ₐ[A(ℓ, R)] (primitiveRoots ℓ A(ℓ, R) → A(ℓ, R)) :=
  (cyclotomicAdjoinRootChangeBase ℓ R A(ℓ, R)).trans
    (cyclotomicAdjoinRootSplit ℓ (primeCyclotomicRoot_isPrimitive ℓ R h)
      (by simpa only [map_natCast] using h.map (algebraMap R A(ℓ, R))))

theorem cyclotomicCoverSelfSplit_root (h : IsUnit (ℓ : R)) (a : primitiveRoots ℓ A(ℓ, R)) :
    cyclotomicCoverSelfSplit ℓ R h (1 ⊗ₜ[R] AdjoinRoot.root (cyclotomic ℓ R)) a = a.val := by
  rw [cyclotomicCoverSelfSplit, AlgEquiv.trans_apply, cyclotomicAdjoinRootChangeBase_root]
  simpa only [AdjoinRoot.mk_X, Polynomial.eval_X] using
    (cyclotomicAdjoinRootSplit_mk ℓ (primeCyclotomicRoot_isPrimitive ℓ R h)
      (by simpa only [map_natCast] using h.map (algebraMap R A(ℓ, R))) X a)

end SelfBaseChange

theorem integerCyclotomicCover_isDomain {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {ℓ} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    IsDomain (AdjoinRoot (cyclotomic ℓ (Localization.Away (ℓ : ℤ)))) := by
  have hnonzero : Submonoid.powers (ℓ : 𝓞 K) ≤ (𝓞 K)⁰ := by
    have hℓ : (ℓ : 𝓞 K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
    rintro _ ⟨n, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_iff_ne_zero.mpr hℓ) n
  letI : IsDomain (Localization.Away (ℓ : 𝓞 K)) :=
    IsLocalization.isDomain_localization hnonzero
  exact MulEquiv.isDomain (Localization.Away (ℓ : 𝓞 K))
    (primeCyclotomicAlgebraLocalizedEquiv ℓ hζ).toMulEquiv

#print axioms cyclotomicAdjoinRootChangeBase_root
#print axioms primitiveRootDifference_isUnit
#print axioms cyclotomicAdjoinRootSplit_mk
#print axioms cyclotomicCoverSelfSplit_root
#print axioms integerCyclotomicCover_isDomain

end

end K124
