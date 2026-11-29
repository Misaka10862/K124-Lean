import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# A split Kummer algebra, with the direction of the root action made explicit

Target: Lean 4.33.1; Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`.

STATUS: source/API reviewed, NOT compiled. No Lean installation or execution was
performed. This file is independent of the other generated files.

The main interface is

  split zeta hfactor hsep :
    AdjoinRoot (X ^ n - 1 : S[X]) ≃ₐ[S] (Fin n → S).

Here `hfactor` is the displayed factorization into `X - C (zeta ^ i.val)`,
and `hsep` says that every difference of distinct indexed roots is a unit.
These are actual hypotheses, not consequences claimed from primitivity alone.
The CRT core works over an arbitrary commutative ring, including rings with
zero divisors. It does not divide by an arbitrary nonzero ring element.

`split_mk`, `split_root`, and `split_algebraMap` specify its forward map exactly.
`coefficientAut n sigma` is a RING automorphism of the quotient, fixing the
named root and acting as `sigma` on coefficients. It is generally not an
S-algebra automorphism.

If `sigma zeta = zeta ^ a` and `zeta` is primitive of order `n > 0`,
`rootPermutation` constructs the permutation i |-> a*i mod n. No separate
coprimality certificate for a is required: injectivity follows from primitivity
and injectivity of sigma, and finiteness gives surjectivity. The two directions are

  sigma (split q i) = split (coefficientAut n sigma q) (rootPermutation ... i),
  split (coefficientAut n sigma q) j = sigma (split q ((rootPermutation ...).symm j)).

Thus the action on value TABLES uses the INVERSE permutation. The more general
`evaluation_naturality` / `split_coefficientAut` take an explicitly supplied
permutation and its root-compatibility certificate.

Fixed-commit source references (line numbers refer to the raw source, 1-based):
* Mathlib/RingTheory/AdjoinRoot.lean: definition at 57-58; named root at 150-151;
  ringHom_ext at 166-171; map/mapRingEquiv at 351-376.
* Mathlib/RingTheory/Ideal/Operations.lean: iInf_span_singleton at 593-597;
  isCoprime_span_singleton_iff at 692-698.
* Mathlib/RingTheory/Ideal/Quotient/Operations.lean: finite CRT at 223-226.
* Mathlib/RingTheory/Polynomial/Quotient.lean: quotientSpanXSubCAlgEquiv at 30-44.
* Mathlib/Algebra/Ring/Equiv.lean: RingEquiv.piCongrRight at 462-467.
* Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean: pow_inj at 124-133.
* Mathlib/Data/Fintype/Card.lean: Finite.surjective_of_injective at 297-306.

All these paths are relative to
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/

Remaining application work: supply the factorization and unit-difference
certificates for the chosen Kummer base ring, and connect this finite algebra
splitting to any particular sheaf or Galois-cohomology construction. No such
arithmetic or etale comparison is asserted here.
-/

noncomputable section

namespace KummerRootSplitAlgebra

open Polynomial
open scoped BigOperators

variable {S : Type*} [CommRing S]

/-! ## A finite family of split, pairwise separated roots -/

section CRT

variable {ι : Type*} [Fintype ι]

/-- The evaluation ideal for one root. -/
def rootIdeal (r : ι → S) (i : ι) : Ideal S[X] :=
  Ideal.span ({X - C (r i)} : Set S[X])

/-- Explicit Bezout identity: invert the root difference, not the variable. -/
theorem linearFactorsCoprime (r : ι → S)
    (hsep : ∀ i j, i ≠ j → IsUnit (r i - r j))
    (i j : ι) (hij : i ≠ j) :
    IsCoprime (X - C (r i) : S[X]) (X - C (r j)) := by
  obtain ⟨u, hu⟩ := hsep i j hij
  refine ⟨-C (↑(u⁻¹) : S), C (↑(u⁻¹) : S), ?_⟩
  calc
    -C (↑(u⁻¹) : S) * (X - C (r i)) +
        C (↑(u⁻¹) : S) * (X - C (r j)) =
        C ((↑(u⁻¹) : S) * (r i - r j)) := by
          simp only [map_mul, map_sub]
          ring
    _ = 1 := by rw [← hu]; simp

/-- Pairwise comaximality needed by the existing ideal CRT. -/
theorem rootIdealsCoprime (r : ι → S)
    (hsep : ∀ i j, i ≠ j → IsUnit (r i - r j)) :
    Pairwise (fun i j => IsCoprime (rootIdeal r i) (rootIdeal r j)) := by
  intro i j hij
  exact (Ideal.isCoprime_span_singleton_iff
    (X - C (r i) : S[X]) (X - C (r j))).2
    (linearFactorsCoprime r hsep i j hij)

/-- The defining principal ideal is the intersection of the evaluation ideals. -/
theorem span_eq_iInf_rootIdeal (f : S[X]) (r : ι → S)
    (hfactor : f = ∏ i, (X - C (r i)))
    (hsep : ∀ i j, i ≠ j → IsUnit (r i - r j)) :
    Ideal.span ({f} : Set S[X]) = ⨅ i, rootIdeal r i := by
  have hi := Ideal.iInf_span_singleton
    (I := fun i => (X - C (r i) : S[X]))
    (fun i j hij => linearFactorsCoprime r hsep i j hij)
  change Ideal.span ({f} : Set S[X]) =
    ⨅ i, Ideal.span ({X - C (r i)} : Set S[X])
  rw [hi, ← hfactor]

/-- CRT followed by the evaluation isomorphism for each linear factor. -/
def crtRingEquiv (f : S[X]) (r : ι → S)
    (hfactor : f = ∏ i, (X - C (r i)))
    (hsep : ∀ i j, i ≠ j → IsUnit (r i - r j)) :
    AdjoinRoot f ≃+* (ι → S) :=
  (Ideal.quotEquivOfEq (span_eq_iInf_rootIdeal f r hfactor hsep)).trans
    ((Ideal.quotientInfRingEquivPiQuotient (rootIdeal r)
      (rootIdealsCoprime r hsep)).trans
      (RingEquiv.piCongrRight fun i =>
        (Polynomial.quotientSpanXSubCAlgEquiv (r i)).toRingEquiv))

@[simp]
theorem crtRingEquiv_mk (f : S[X]) (r : ι → S)
    (hfactor : f = ∏ i, (X - C (r i)))
    (hsep : ∀ i j, i ≠ j → IsUnit (r i - r j))
    (p : S[X]) (i : ι) :
    crtRingEquiv f r hfactor hsep (AdjoinRoot.mk f p) i = p.eval (r i) := by
  rfl

/-- The preceding ring equivalence respects the given S-algebra structures. -/
def splitAlgEquiv (f : S[X]) (r : ι → S)
    (hfactor : f = ∏ i, (X - C (r i)))
    (hsep : ∀ i j, i ≠ j → IsUnit (r i - r j)) :
    AdjoinRoot f ≃ₐ[S] (ι → S) where
  __ := crtRingEquiv f r hfactor hsep
  commutes' s := by
    funext i
    change crtRingEquiv f r hfactor hsep (AdjoinRoot.mk f (C s)) i = s
    rw [crtRingEquiv_mk, Polynomial.eval_C]

@[simp]
theorem splitAlgEquiv_mk (f : S[X]) (r : ι → S)
    (hfactor : f = ∏ i, (X - C (r i)))
    (hsep : ∀ i j, i ≠ j → IsUnit (r i - r j))
    (p : S[X]) (i : ι) :
    splitAlgEquiv f r hfactor hsep (AdjoinRoot.mk f p) i = p.eval (r i) :=
  crtRingEquiv_mk f r hfactor hsep p i

end CRT

/-! ## The Kummer quotient and its coefficient automorphism -/

/-- This is Mathlib's actual polynomial quotient, not a replacement model. -/
abbrev KummerAlgebra (S : Type*) [CommRing S] (n : ℕ) :=
  AdjoinRoot (X ^ n - 1 : S[X])

/-- Coefficientwise sigma, fixing the named root. Generally semilinear over S. -/
def coefficientAut (n : ℕ) (σ : S ≃+* S) :
    KummerAlgebra S n ≃+* KummerAlgebra S n :=
  AdjoinRoot.mapRingEquiv σ (X ^ n - 1 : S[X]) (X ^ n - 1 : S[X])
    (Associated.of_eq (by simp))

@[simp]
theorem coefficientAut_root (n : ℕ) (σ : S ≃+* S) :
    coefficientAut n σ (AdjoinRoot.root (X ^ n - 1 : S[X])) =
      AdjoinRoot.root (X ^ n - 1 : S[X]) := by
  simp [coefficientAut]

@[simp]
theorem coefficientAut_of (n : ℕ) (σ : S ≃+* S) (s : S) :
    coefficientAut n σ (AdjoinRoot.of (X ^ n - 1 : S[X]) s) =
      AdjoinRoot.of (X ^ n - 1 : S[X]) (σ s) := by
  simp [coefficientAut]

section KummerSplit

variable {n : ℕ} (ζ : S)
variable (hfactor : (X ^ n - 1 : S[X]) = ∏ i : Fin n, (X - C (ζ ^ i.val)))
variable (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (ζ ^ i.val - ζ ^ j.val))

/-- Evaluation at the ordered powers of zeta is an S-algebra equivalence. -/
def split : KummerAlgebra S n ≃ₐ[S] (Fin n → S) :=
  splitAlgEquiv (X ^ n - 1) (fun i : Fin n => ζ ^ i.val) hfactor hsep

@[simp]
theorem split_mk (p : S[X]) (i : Fin n) :
    split ζ hfactor hsep (AdjoinRoot.mk (X ^ n - 1 : S[X]) p) i =
      p.eval (ζ ^ i.val) :=
  splitAlgEquiv_mk _ _ hfactor hsep p i

@[simp]
theorem split_root (i : Fin n) :
    split ζ hfactor hsep (AdjoinRoot.root (X ^ n - 1 : S[X])) i = ζ ^ i.val := by
  change split ζ hfactor hsep (AdjoinRoot.mk _ X) i = ζ ^ i.val
  rw [split_mk, Polynomial.eval_X]

@[simp]
theorem split_algebraMap (s : S) (i : Fin n) :
    split ζ hfactor hsep (algebraMap S (KummerAlgebra S n) s) i = s := by
  change split ζ hfactor hsep (AdjoinRoot.mk _ (C s)) i = s
  rw [split_mk, Polynomial.eval_C]

@[simp]
theorem split_of (s : S) (i : Fin n) :
    split ζ hfactor hsep (AdjoinRoot.of (X ^ n - 1 : S[X]) s) i = s :=
  split_algebraMap ζ hfactor hsep s i

/-- The tuple of roots is precisely the image of the named root. -/
theorem split_symm_roots :
    (split ζ hfactor hsep).symm (fun i : Fin n => ζ ^ i.val) =
      AdjoinRoot.root (X ^ n - 1 : S[X]) := by
  apply (split ζ hfactor hsep).injective
  ext i
  simp

/-- Equality in the quotient is detected by all root evaluations. -/
theorem split_ext {q q' : KummerAlgebra S n}
    (h : ∀ i, split ζ hfactor hsep q i = split ζ hfactor hsep q' i) : q = q' :=
  (split ζ hfactor hsep).injective (funext h)

/-- Forward-index form of the naturality square. -/
theorem evaluation_naturality (σ : S ≃+* S) (ρ : Equiv.Perm (Fin n))
    (hρ : ∀ i : Fin n, σ (ζ ^ i.val) = ζ ^ (ρ i).val)
    (q : KummerAlgebra S n) (i : Fin n) :
    σ (split ζ hfactor hsep q i) =
      split ζ hfactor hsep (coefficientAut n σ q) (ρ i) := by
  let ev (j : Fin n) : KummerAlgebra S n →+* S :=
    (Pi.evalRingHom (fun _ : Fin n => S) j).comp
      (split ζ hfactor hsep).toRingEquiv.toRingHom
  have ho (j : Fin n) (s : S) :
      ev j (AdjoinRoot.of (X ^ n - 1 : S[X]) s) = s :=
    split_of ζ hfactor hsep s j
  have hr (j : Fin n) :
      ev j (AdjoinRoot.root (X ^ n - 1 : S[X])) = ζ ^ j.val :=
    split_root ζ hfactor hsep j
  have H : σ.toRingHom.comp (ev i) =
      (ev (ρ i)).comp (coefficientAut n σ).toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro s
      change σ (ev i (AdjoinRoot.of (X ^ n - 1 : S[X]) s)) =
        ev (ρ i) (coefficientAut n σ (AdjoinRoot.of (X ^ n - 1 : S[X]) s))
      rw [ho, coefficientAut_of, ho]
    · change σ (ev i (AdjoinRoot.root (X ^ n - 1 : S[X]))) =
        ev (ρ i) (coefficientAut n σ (AdjoinRoot.root (X ^ n - 1 : S[X])))
      rw [hr, coefficientAut_root, hr]
      exact hρ i
  exact DFunLike.congr_fun H q

/-- Fixed-output-coordinate form: value tables use the inverse permutation. -/
theorem split_coefficientAut (σ : S ≃+* S) (ρ : Equiv.Perm (Fin n))
    (hρ : ∀ i : Fin n, σ (ζ ^ i.val) = ζ ^ (ρ i).val)
    (q : KummerAlgebra S n) (j : Fin n) :
    split ζ hfactor hsep (coefficientAut n σ q) j =
      σ (split ζ hfactor hsep q (ρ.symm j)) := by
  simpa only [Equiv.apply_symm_apply] using
    (evaluation_naturality ζ hfactor hsep σ ρ hρ q (ρ.symm j)).symm

end KummerSplit

/-! ## Constructing i |-> a*i mod n as an actual permutation -/

/-- Reduction of exponents uses only the power-one identity. -/
theorem pow_mod_eq {n : ℕ} {ζ : S} (hζ : ζ ^ n = 1) (m : ℕ) :
    ζ ^ (m % n) = ζ ^ m := by
  calc
    ζ ^ (m % n) = ζ ^ (m % n) * (ζ ^ n) ^ (m / n) := by
      rw [hζ, one_pow, mul_one]
    _ = ζ ^ (m % n + n * (m / n)) := by rw [pow_add, pow_mul]
    _ = ζ ^ m := by rw [Nat.mod_add_div]

/-- Forward root index, with the modulus and multiplication order visible. -/
def mulIndex {n : ℕ} (hn : 0 < n) (a : ℕ) (i : Fin n) : Fin n :=
  ⟨(a * i.val) % n, Nat.mod_lt _ hn⟩

/-- The coefficient automorphism sends root i to root (a*i mod n). -/
theorem mulIndex_root {n : ℕ} {ζ : S} (hn : 0 < n) (hζ : ζ ^ n = 1)
    (σ : S ≃+* S) (a : ℕ) (hσ : σ ζ = ζ ^ a) (i : Fin n) :
    σ (ζ ^ i.val) = ζ ^ (mulIndex hn a i).val := by
  change σ (ζ ^ i.val) = ζ ^ ((a * i.val) % n)
  rw [map_pow, hσ, ← pow_mul, pow_mod_eq hζ]

/-- Primitivity and sigma's injectivity prove that multiplication of indices is injective. -/
theorem mulIndex_injective {n : ℕ} {ζ : S} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) (σ : S ≃+* S) (a : ℕ)
    (hσ : σ ζ = ζ ^ a) : Function.Injective (mulIndex hn a) := by
  intro i j hij
  apply Fin.ext
  apply hζ.pow_inj i.isLt j.isLt
  apply σ.injective
  calc
    σ (ζ ^ i.val) = ζ ^ (mulIndex hn a i).val :=
      mulIndex_root hn hζ.pow_eq_one σ a hσ i
    _ = ζ ^ (mulIndex hn a j).val :=
      congrArg (fun k : Fin n => ζ ^ k.val) hij
    _ = σ (ζ ^ j.val) :=
      (mulIndex_root hn hζ.pow_eq_one σ a hσ j).symm

/-- An actual permutation, not a postulated permutation certificate. -/
def rootPermutation {n : ℕ} {ζ : S} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) (σ : S ≃+* S) (a : ℕ)
    (hσ : σ ζ = ζ ^ a) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (mulIndex hn a)
    ⟨mulIndex_injective hn hζ σ a hσ,
      Finite.surjective_of_injective (mulIndex_injective hn hζ σ a hσ)⟩

@[simp]
theorem rootPermutation_apply {n : ℕ} {ζ : S} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) (σ : S ≃+* S) (a : ℕ)
    (hσ : σ ζ = ζ ^ a) (i : Fin n) :
    rootPermutation hn hζ σ a hσ i = mulIndex hn a i := rfl

section PowerNaturality

variable {n : ℕ} {ζ : S} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
variable (hfactor : (X ^ n - 1 : S[X]) = ∏ i : Fin n, (X - C (ζ ^ i.val)))
variable (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (ζ ^ i.val - ζ ^ j.val))
variable (σ : S ≃+* S) (a : ℕ) (hσ : σ ζ = ζ ^ a)

include hζ hσ in
/-- Naturality with the forward modular index written as an explicit `Fin`. -/
theorem evaluation_naturality_pow (q : KummerAlgebra S n) (i : Fin n) :
    σ (split ζ hfactor hsep q i) =
      split ζ hfactor hsep (coefficientAut n σ q)
        ⟨(a * i.val) % n, Nat.mod_lt _ hn⟩ := by
  exact evaluation_naturality ζ hfactor hsep σ
    (rootPermutation hn hζ σ a hσ)
    (fun j => mulIndex_root hn hζ.pow_eq_one σ a hσ j) q i

/-- Naturality on a value table, with the inverse permutation made explicit. -/
theorem split_coefficientAut_pow (q : KummerAlgebra S n) (j : Fin n) :
    split ζ hfactor hsep (coefficientAut n σ q) j =
      σ (split ζ hfactor hsep q ((rootPermutation hn hζ σ a hσ).symm j)) := by
  exact split_coefficientAut ζ hfactor hsep σ
    (rootPermutation hn hζ σ a hσ)
    (fun i => mulIndex_root hn hζ.pow_eq_one σ a hσ i) q j

/-- Transporting the quotient automorphism to the product algebra. -/
theorem transported_coefficientAut (t : Fin n → S) (j : Fin n) :
    split ζ hfactor hsep
        (coefficientAut n σ ((split ζ hfactor hsep).symm t)) j =
      σ (t ((rootPermutation hn hζ σ a hσ).symm j)) := by
  simpa only [AlgEquiv.apply_symm_apply] using
    split_coefficientAut_pow hn hζ hfactor hsep σ a hσ
      ((split ζ hfactor hsep).symm t) j

end PowerNaturality

#print axioms split
#print axioms split_mk
#print axioms evaluation_naturality_pow
#print axioms transported_coefficientAut

end KummerRootSplitAlgebra
