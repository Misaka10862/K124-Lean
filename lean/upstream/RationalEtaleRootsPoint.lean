import EtaleRootsModuleStalk
import EtaleRootFiberAutomorphisms
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The roots-of-unity stalk over the arithmetic scheme at the rational geometric point. -/

namespace K124

open AlgebraicGeometry CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "ℚ̄" => AlgebraicClosure ℚ

abbrev invertedIntegers (n : ℕ) := Localization.Away ((n : ℕ) : ℤ)

/-- The canonical embedding of the integers with `n` inverted into the rational algebraic closure. -/
def invertedIntegersToRationalClosure (n : ℕ) [NeZero n] : invertedIntegers n →+* ℚ̄ :=
  IsLocalization.Away.lift (g := algebraMap ℤ ℚ̄) (n : ℤ) (by
    rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n)))

/-- The localization algebra structure on the geometric coefficient field. -/
def rationalEtaleAlgebra (n : ℕ) [NeZero n] : Algebra (invertedIntegers n) ℚ̄ :=
  (invertedIntegersToRationalClosure n).toAlgebra

attribute [local instance] rationalEtaleAlgebra

/-- A rational-field automorphism fixes the localization image, by uniqueness of localization. -/
def rationalGaloisAtEtalePoint (n : ℕ) [NeZero n] (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) :
    ℚ̄ ≃ₐ[invertedIntegers n] ℚ̄ where
  __ := σ.toRingEquiv
  commutes' x := by
    let f := invertedIntegersToRationalClosure n
    have hf : f.comp (algebraMap ℤ (invertedIntegers n)) = algebraMap ℤ ℚ̄ :=
      IsLocalization.Away.lift_comp _ _
    have hs : σ.toRingHom.comp f = f := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (n : ℤ))
      rw [RingHom.comp_assoc, hf]
      exact Subsingleton.elim _ _
    exact RingHom.congr_fun hs x

/-- The geometric point supplied by the rational algebraic closure. -/
def rationalEtaleGeometricPoint (n : ℕ) [NeZero n] : Spec (.of ℚ̄) ⟶ integerPrimeInvertedSpec n :=
  Spec.map (CommRingCat.ofHom (invertedIntegersToRationalClosure n))

private theorem rootOrderIsUnit (m : ℕ) : IsUnit (m + 1 : invertedIntegers (m + 1)) := by
  simpa only [Nat.cast_add, Nat.cast_one] using isUnit_in_integerPrimeInvertedRing (m + 1)

/-- The stalk of the actual roots-of-unity module over `Spec Z[1/(m+1)]`. -/
def rationalEtaleRootsStalkEquiv (m : ℕ) :
    (((Scheme.pointSmallEtale (rationalEtaleGeometricPoint (m + 1))).presheafFiber
      (A := ModuleCat (ZMod (m + 1)))).obj
        (etaleRootsPresheaf (integerPrimeInvertedSpec (m + 1)) (m + 1))) ≃ₗ[ZMod (m + 1)]
      (commRingRootsOfUnity (m + 1)).obj (CommRingCat.of ℚ̄) :=
  affineRootModuleStalkEquiv (invertedIntegers (m + 1)) ℚ̄ m (rootOrderIsUnit m)

/-- The actual rational Galois automorphism acts on the representing fiber by its action on roots. -/
theorem rationalEtaleRootsFiberAction (m : ℕ) (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄)
    (v : (Scheme.pointSmallEtale (rationalEtaleGeometricPoint (m + 1))).fiber.obj
      (affineRootObject (invertedIntegers (m + 1)) m (rootOrderIsUnit m))) :
    affineRootGeometricFiberEquiv (invertedIntegers (m + 1)) m ℚ̄ (rootOrderIsUnit m)
      (affineRootFiberAction (invertedIntegers (m + 1)) ℚ̄ m (rootOrderIsUnit m)
        (rationalGaloisAtEtalePoint (m + 1) σ) v) =
    restrictRootsOfUnity σ.toRingHom.toMonoidHom (m + 1)
      (affineRootGeometricFiberEquiv (invertedIntegers (m + 1)) m ℚ̄ (rootOrderIsUnit m) v) :=
  affineRootFiberAction_value (invertedIntegers (m + 1)) ℚ̄ m (rootOrderIsUnit m)
    (rationalGaloisAtEtalePoint (m + 1) σ) v

#print axioms rationalGaloisAtEtalePoint
#print axioms rationalEtaleRootsStalkEquiv
#print axioms rationalEtaleRootsFiberAction

end

end K124
