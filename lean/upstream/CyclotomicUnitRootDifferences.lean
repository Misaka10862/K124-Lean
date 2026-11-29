import KummerRootSplitAlgebra
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Cyclotomic factorization and invertible root differences

Target: Lean 4.33.1; Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`.

STATUS: public-source/API review only; NOT COMPILED. No Lean installation or
execution was performed. The imported, previously delivered
`KummerRootSplitAlgebra.lean` was also not compiled. Place that file on the same
Lean import path. The accompanying ZIP includes its unchanged contents.

## Interfaces and precise assumptions

All declarations are in `CyclotomicUnitRootDifferences`.

* `factorization zeta hn hprim`:
  `[CommRing S] [IsDomain S]`, `hn : 0 < n`,
  `hprim : IsPrimitiveRoot zeta n`.
  Its conclusion is the exact `Fin n`-indexed factorization required by
  `KummerRootSplitAlgebra.split`. Invertibility of `n` is NOT required here.

* `eval_derivative_prod_X_sub_C`:
  `[CommRing S]`, a finite indexed family, and membership of the chosen index.
  Neither injectivity of the family nor an integral-domain hypothesis is used.

* `prod_root_differences_eq`:
  `[CommRing S]` and the displayed factorization only. It identifies the product
  over all indices other than `i` with `n * (zeta ^ i.val) ^ (n - 1)`.

* `root_differences_isUnit zeta hn hpow hfactor hnunit i j hij`:
  `[CommRing S]`, `hn : 0 < n`, `hpow : zeta ^ n = 1`, the factorization,
  and `hnunit : IsUnit (n : S)`; `hij : i != j`.
  NO `IsDomain`, `Nontrivial`, `NoZeroDivisors`, primitivity, root-injectivity,
  or unit-difference assumption occurs in this theorem.

* `splitOfFactorization`: the previous commutative-ring assumptions directly
  give the Kummer algebra splitting; the unit-difference certificate is proved,
  not supplied.

* `split zeta hn hprim hnunit`:
  `[CommRing S] [IsDomain S]`, positive `n`, a primitive root, and invertible `n`.
  Both old certificate hypotheses have been discharged. Its type is

    AdjoinRoot (X ^ n - 1 : S[X]) ≃ₐ[S] (Fin n → S).

  `split_mk`, `split_root`, and `split_algebraMap` specify the forward map.
  `split_symm_roots` specifies the inverse image of the tuple of roots.

The case `n = 1` is included: the product with one index removed is empty.
No division by an arbitrary nonzero element, characteristic-zero assumption,
or implicit field extension is used. The general-ring result permits zero
rings, products of rings, and rings with nilpotents, subject to its hypotheses.

## Proof outline

For the integral-domain factorization, use Mathlib's
`Polynomial.X_pow_sub_one_eq_prod` and reindex its `nthRootsFinset` by
`i : Fin n |-> zeta ^ i.val`. Primitivity gives injectivity and exhaustiveness.

For the unit certificate, peel the `i`-th factor off the product and evaluate
its derivative at `zeta ^ i.val`. The factor itself evaluates to zero and its
derivative to one. Consequently

    product_{j != i} (zeta^i - zeta^j) = n * (zeta^i)^(n-1).

The right side is a unit. Isolating the `j`-th factor and using
`isUnit_of_mul_isUnit_left` proves that the individual difference is a unit.
This is a unit argument, NOT cancellation in an integral domain.

## Fixed-commit public sources

Paths below are relative to
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/

* `Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean`:
  `Polynomial.X_pow_sub_one_eq_prod` (lines 107-117).
* `Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean`:
  `IsPrimitiveRoot.pow_inj` (124-133),
  `IsPrimitiveRoot.eq_pow_of_pow_eq_one` (509-516).
* `Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean`:
  `Finset.prod_bij` (423-427).
* `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean`:
  `Finset.mul_prod_erase` (671-673).
* `Mathlib/Algebra/Polynomial/Derivative.lean`:
  `Polynomial.derivative_X_pow` (92-93),
  `Polynomial.derivative_mul` (207-221),
  `Polynomial.derivative_X_sub_C` (583-584).
* `Mathlib/Algebra/Polynomial/Eval/Defs.lean`:
  `Polynomial.eval_prod` (628-630).
* `Mathlib/Algebra/Group/Units/Defs.lean`:
  `IsUnit.of_mul_eq_one` (359-361), `IsUnit.mul`, `IsUnit.pow`,
  `isUnit_of_mul_isUnit_left` (427-430).

The three import commands at the top are the actual imports of this file.
No blanket `import Mathlib` or new tactic import is used here. The dependency's
imports remain unchanged. Source inspection does not replace elaboration or
kernel checking, and no compile success is asserted.
-/

noncomputable section

namespace CyclotomicUnitRootDifferences

open Polynomial
open scoped BigOperators

variable {S : Type*} [CommRing S]

/-! ## 1. The `Fin n`-indexed factorization over an integral domain -/

section DomainFactorization

variable [IsDomain S] {n : ℕ}

/-- The exact ordered factorization needed by `KummerRootSplitAlgebra.split`.
Invertibility of `n` is not an assumption of this theorem. -/
theorem factorization (ζ : S) (hn : 0 < n) (hprim : IsPrimitiveRoot ζ n) :
    (X ^ n - 1 : S[X]) = ∏ i : Fin n, (X - C (ζ ^ i.val)) := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  rw [Polynomial.X_pow_sub_one_eq_prod hn hprim]
  symm
  refine Finset.prod_bij (fun (i : Fin n) _ => ζ ^ i.val) ?_ ?_ ?_ ?_
  · intro i _
    apply (Polynomial.mem_nthRootsFinset hn (1 : S)).2
    rw [← pow_mul, Nat.mul_comm i.val n, pow_mul, hprim.pow_eq_one, one_pow]
  · intro i _ j _ hij
    exact Fin.ext (hprim.pow_inj i.isLt j.isLt hij)
  · intro r hr
    obtain ⟨m, hm, hmr⟩ := hprim.eq_pow_of_pow_eq_one
      ((Polynomial.mem_nthRootsFinset hn (1 : S)).1 hr)
    exact ⟨⟨m, hm⟩, Finset.mem_univ _, hmr⟩
  · intro i _
    rfl

end DomainFactorization

/-! ## 2. The derivative and unit argument over an arbitrary commutative ring -/

section GeneralRing

/-- Evaluate a split polynomial's derivative at one indexed root.
Repeated roots are allowed; in that case the corresponding product can be zero.
The proof uses the product rule, not cancellation or separability. -/
theorem eval_derivative_prod_X_sub_C
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → S)
    (i : ι) (hi : i ∈ s) :
    (Polynomial.derivative (∏ j ∈ s, (X - C (r j) : S[X]))).eval (r i) =
      ∏ j ∈ s.erase i, (r i - r j) := by
  rw [← Finset.mul_prod_erase s (fun j => (X - C (r j) : S[X])) hi]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul, one_mul, add_zero, Polynomial.eval_prod]

variable {n : ℕ}

/-- A root of unity of positive exponent is a unit, even with zero divisors. -/
theorem root_isUnit (ζ : S) (hn : 0 < n) (hpow : ζ ^ n = 1) : IsUnit ζ := by
  refine IsUnit.of_mul_eq_one (ζ ^ (n - 1)) ?_
  rw [← pow_succ', Nat.sub_one_add_one hn.ne', hpow]

/-- Derivative certificate. The factorization alone supplies this equality. -/
theorem prod_root_differences_eq (ζ : S)
    (hfactor : (X ^ n - 1 : S[X]) = ∏ j : Fin n, (X - C (ζ ^ j.val)))
    (i : Fin n) :
    (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      (ζ ^ i.val - ζ ^ j.val)) =
        (n : S) * (ζ ^ i.val) ^ (n - 1) := by
  calc
    (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
        (ζ ^ i.val - ζ ^ j.val)) =
        (Polynomial.derivative
          (∏ j : Fin n, (X - C (ζ ^ j.val) : S[X]))).eval (ζ ^ i.val) :=
      (eval_derivative_prod_X_sub_C Finset.univ
        (fun j : Fin n => ζ ^ j.val) i (Finset.mem_univ i)).symm
    _ = (n : S) * (ζ ^ i.val) ^ (n - 1) := by
      rw [← hfactor]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_one, sub_zero, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- In a commutative ring, a split `X^n - 1` with invertible `n` has
pairwise unit root differences. This theorem has NO integral-domain hypothesis. -/
theorem root_differences_isUnit (ζ : S) (hn : 0 < n) (hpow : ζ ^ n = 1)
    (hfactor : (X ^ n - 1 : S[X]) = ∏ j : Fin n, (X - C (ζ ^ j.val)))
    (hnunit : IsUnit (n : S)) (i j : Fin n) (hij : i ≠ j) :
    IsUnit (ζ ^ i.val - ζ ^ j.val) := by
  have hζunit : IsUnit ζ := root_isUnit ζ hn hpow
  have hprod : IsUnit (∏ k ∈ (Finset.univ : Finset (Fin n)).erase i,
      (ζ ^ i.val - ζ ^ k.val)) := by
    rw [prod_root_differences_eq ζ hfactor i]
    exact hnunit.mul ((hζunit.pow i.val).pow (n - 1))
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase
    ((Finset.univ : Finset (Fin n)).erase i)
    (fun k : Fin n => ζ ^ i.val - ζ ^ k.val) hj] at hprod
  exact isUnit_of_mul_isUnit_left hprod

/-- A commutative-ring entry point that proves the unit-difference certificate
from the remaining data instead of asking the caller to supply it. -/
def splitOfFactorization (ζ : S) (hn : 0 < n) (hpow : ζ ^ n = 1)
    (hfactor : (X ^ n - 1 : S[X]) = ∏ j : Fin n, (X - C (ζ ^ j.val)))
    (hnunit : IsUnit (n : S)) :
    AdjoinRoot (X ^ n - 1 : S[X]) ≃ₐ[S] (Fin n → S) :=
  KummerRootSplitAlgebra.split ζ hfactor
    (root_differences_isUnit ζ hn hpow hfactor hnunit)

@[simp]
theorem splitOfFactorization_root (ζ : S) (hn : 0 < n) (hpow : ζ ^ n = 1)
    (hfactor : (X ^ n - 1 : S[X]) = ∏ j : Fin n, (X - C (ζ ^ j.val)))
    (hnunit : IsUnit (n : S)) (i : Fin n) :
    splitOfFactorization ζ hn hpow hfactor hnunit
      (AdjoinRoot.root (X ^ n - 1 : S[X])) i = ζ ^ i.val :=
  KummerRootSplitAlgebra.split_root ζ hfactor
    (root_differences_isUnit ζ hn hpow hfactor hnunit) i

end GeneralRing

/-! ## 3. Direct integral-domain entry point: neither certificate is an input -/

section DomainSplitting

variable [IsDomain S] {n : ℕ}

/-- Split the Kummer algebra when `n` is invertible and a primitive root exists.
Both the polynomial factorization and unit-difference hypotheses of the earlier
CRT module are discharged internally. -/
def split (ζ : S) (hn : 0 < n) (hprim : IsPrimitiveRoot ζ n)
    (hnunit : IsUnit (n : S)) :
    AdjoinRoot (X ^ n - 1 : S[X]) ≃ₐ[S] (Fin n → S) :=
  splitOfFactorization ζ hn hprim.pow_eq_one
    (factorization ζ hn hprim) hnunit

/-- The forward map is polynomial evaluation, with the stated index convention. -/
@[simp]
theorem split_mk (ζ : S) (hn : 0 < n) (hprim : IsPrimitiveRoot ζ n)
    (hnunit : IsUnit (n : S)) (P : S[X]) (i : Fin n) :
    split ζ hn hprim hnunit (AdjoinRoot.mk (X ^ n - 1 : S[X]) P) i =
      P.eval (ζ ^ i.val) :=
  KummerRootSplitAlgebra.split_mk ζ (factorization ζ hn hprim)
    (root_differences_isUnit ζ hn hprim.pow_eq_one
      (factorization ζ hn hprim) hnunit) P i

/-- The named root maps to the tuple `(zeta ^ i.val)_i`. -/
@[simp]
theorem split_root (ζ : S) (hn : 0 < n) (hprim : IsPrimitiveRoot ζ n)
    (hnunit : IsUnit (n : S)) (i : Fin n) :
    split ζ hn hprim hnunit (AdjoinRoot.root (X ^ n - 1 : S[X])) i =
      ζ ^ i.val :=
  splitOfFactorization_root ζ hn hprim.pow_eq_one
    (factorization ζ hn hprim) hnunit i

/-- Scalars map to constant tuples. -/
@[simp]
theorem split_algebraMap (ζ : S) (hn : 0 < n) (hprim : IsPrimitiveRoot ζ n)
    (hnunit : IsUnit (n : S)) (s : S) (i : Fin n) :
    split ζ hn hprim hnunit
      (algebraMap S (AdjoinRoot (X ^ n - 1 : S[X])) s) i = s :=
  KummerRootSplitAlgebra.split_algebraMap ζ (factorization ζ hn hprim)
    (root_differences_isUnit ζ hn hprim.pow_eq_one
      (factorization ζ hn hprim) hnunit) s i

/-- The tuple of roots has the named root as its inverse image. -/
theorem split_symm_roots (ζ : S) (hn : 0 < n) (hprim : IsPrimitiveRoot ζ n)
    (hnunit : IsUnit (n : S)) :
    (split ζ hn hprim hnunit).symm (fun i : Fin n => ζ ^ i.val) =
      AdjoinRoot.root (X ^ n - 1 : S[X]) :=
  KummerRootSplitAlgebra.split_symm_roots ζ (factorization ζ hn hprim)
    (root_differences_isUnit ζ hn hprim.pow_eq_one
      (factorization ζ hn hprim) hnunit)

end DomainSplitting

#print axioms factorization
#print axioms root_differences_isUnit
#print axioms split_root

end CyclotomicUnitRootDifferences
