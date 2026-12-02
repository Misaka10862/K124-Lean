import CyclotomicCoverSplitCoordinates

/-!
# The split self-base change over the actual prime-inverted integer ring

Target: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The domain hypothesis of the generic split-cover construction is discharged
using the existing isomorphism with the localized cyclotomic integer ring.
No domain instance, root-difference hypothesis, or splitting equivalence is
assumed as an extra input.
-/

namespace K124

open Algebra NumberField Polynomial
open scoped TensorProduct

noncomputable section

variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {K : Type} [Field K] [NumberField K]
variable [IsCyclotomicExtension {ℓ} ℚ K] {ζ : K}

/-- Actual self-base-change splitting over `Localization.Away (ℓ : ℤ)`.
The `letI` in the result installs the proved domain structure explicitly. -/
def integerCyclotomicCoverSelfSplit (hζ : IsPrimitiveRoot ζ ℓ) :
    let R := Localization.Away (ℓ : ℤ)
    let A := AdjoinRoot (cyclotomic ℓ R)
    letI : IsDomain A := integerCyclotomicCover_isDomain ℓ hζ
    A ⊗[R] A ≃ₐ[A] (primitiveRoots ℓ A → A) := by
  let R := Localization.Away (ℓ : ℤ)
  let A := AdjoinRoot (cyclotomic ℓ R)
  letI : IsDomain A := integerCyclotomicCover_isDomain ℓ hζ
  have hℓ : IsUnit (ℓ : R) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := R) (ℓ : ℤ))
  exact cyclotomicCoverSelfSplit ℓ R hℓ

/-- The specialized equivalence has the same explicit primitive-root coordinates. -/
theorem integerCyclotomicCoverSelfSplit_root (hζ : IsPrimitiveRoot ζ ℓ) :
    let R := Localization.Away (ℓ : ℤ)
    let A := AdjoinRoot (cyclotomic ℓ R)
    letI : IsDomain A := integerCyclotomicCover_isDomain ℓ hζ
    ∀ a : primitiveRoots ℓ A,
      integerCyclotomicCoverSelfSplit ℓ hζ
        (1 ⊗ₜ[R] AdjoinRoot.root (cyclotomic ℓ R)) a = a.val := by
  let R := Localization.Away (ℓ : ℤ)
  let A := AdjoinRoot (cyclotomic ℓ R)
  letI : IsDomain A := integerCyclotomicCover_isDomain ℓ hζ
  have hℓ : IsUnit (ℓ : R) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := R) (ℓ : ℤ))
  dsimp only
  intro a
  exact cyclotomicCoverSelfSplit_root ℓ R hℓ a

/-- The first-factor coefficient is the same value in every component. -/
theorem integerCyclotomicCoverSelfSplit_algebraMap (hζ : IsPrimitiveRoot ζ ℓ) :
    let R := Localization.Away (ℓ : ℤ)
    let A := AdjoinRoot (cyclotomic ℓ R)
    letI : IsDomain A := integerCyclotomicCover_isDomain ℓ hζ
    ∀ (x : A) (a : primitiveRoots ℓ A),
      integerCyclotomicCoverSelfSplit ℓ hζ
        (algebraMap A (A ⊗[R] A) x) a = x := by
  let R := Localization.Away (ℓ : ℤ)
  let A := AdjoinRoot (cyclotomic ℓ R)
  letI : IsDomain A := integerCyclotomicCover_isDomain ℓ hζ
  dsimp only
  intro x a
  exact congrFun ((integerCyclotomicCoverSelfSplit ℓ hζ).commutes x) a

#print axioms integerCyclotomicCoverSelfSplit
#print axioms integerCyclotomicCoverSelfSplit_root
#print axioms integerCyclotomicCoverSelfSplit_algebraMap

/-- The canonical cyclotomic number field supplies the primitive root needed
by the integral-domain proof for the prime-inverted cover. -/
theorem primeIntegerCyclotomicCover_isDomain :
    IsDomain (AdjoinRoot (cyclotomic ℓ (Localization.Away (ℓ : ℤ)))) := by
  letI : NeZero (ℓ : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero⟩
  letI : IsCyclotomicExtension {ℓ} ℚ (CyclotomicField ℓ ℚ) :=
    CyclotomicField.isCyclotomicExtension ℓ ℚ
  exact integerCyclotomicCover_isDomain (K := CyclotomicField ℓ ℚ) ℓ
    (IsCyclotomicExtension.zeta_spec ℓ ℚ (CyclotomicField ℓ ℚ))

/-- Self-base-change splitting for every prime, with no auxiliary choice
of a number field or a primitive root in the statement. -/
def primeIntegerCyclotomicCoverSelfSplit :
    let R := Localization.Away (ℓ : ℤ)
    let A := AdjoinRoot (cyclotomic ℓ R)
    letI : IsDomain A := primeIntegerCyclotomicCover_isDomain ℓ
    A ⊗[R] A ≃ₐ[A] (primitiveRoots ℓ A → A) := by
  let R := Localization.Away (ℓ : ℤ)
  letI : IsDomain (AdjoinRoot (cyclotomic ℓ R)) := primeIntegerCyclotomicCover_isDomain ℓ
  exact cyclotomicCoverSelfSplit ℓ R
    (by simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (ℓ : ℤ))

#print axioms primeIntegerCyclotomicCover_isDomain
#print axioms primeIntegerCyclotomicCoverSelfSplit

end

end K124
