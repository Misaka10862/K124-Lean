import EtaleTateStalkAction
import RationalEtaleStalkCyclotomic

/-! The point action on the rational étale Tate stalk has the expected cyclotomic exponent. -/

namespace K124

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain GroundTheory.ProfCoh GroundTheory.Global

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

local notation "ℚ̄" => AlgebraicClosure ℚ

attribute [local instance] rationalEtaleAlgebra
open private rootOrderIsUnit from RationalEtaleRootsPoint
open private pointPresheafAction_germ from EtaleTateStalkAction

variable (m : ℕ)

local notation "X" => integerPrimeInvertedSpec (m + 1)
local notation "p" => Scheme.pointSmallEtale (rationalEtaleGeometricPoint (m + 1))
local notation "MR" => ModuleCat (ZMod (m + 1))
local notation "M" => etaleRootsPresheaf X (m + 1)
local notation "T" => etaleTatePresheaf X (m + 1)

/-- The endomorphism of the arithmetic site point induced by a rational
Galois element, defined by precomposition on geometric lifts. -/
def rationalEtalePointAction (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) : p ⟶ p where
  hom :=
    { app U := ↾fun x => affineGeometricPointMap (invertedIntegers (m + 1)) ℚ̄
        (rationalGaloisAtEtalePoint (m + 1) σ) ≫ x
      naturality := by
        intro U V f
        ext x
        exact (Category.assoc _ _ _).symm }

theorem rationalEtaleRootStalkAction_eq_pointAction (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) :
    rationalEtaleRootStalkAction m σ = ((rationalEtalePointAction m σ).presheafFiber (A := MR)).app M := by
  apply (p).presheafFiber_hom_ext
  intro U x
  rw [pointPresheafAction_germ X (m + 1) p (rationalEtalePointAction m σ) M U x]
  apply ConcreteCategory.hom_ext
  intro z
  exact affineRootsStalkAction_germ (invertedIntegers (m + 1)) ℚ̄ m (rootOrderIsUnit m)
    (rationalGaloisAtEtalePoint (m + 1) σ) U x z

/-- Trivialize the Tate stalk by the chosen primitive root and its tensor powers. -/
def rationalEtaleTateCoordinate {ζ : ℚ̄} (hζ : IsPrimitiveRoot ζ (m + 1)) (k : ℕ) :
    (((p).presheafFiber (A := MR)).obj (T k)) ≃ₗ[ZMod (m + 1)] ZMod (m + 1) :=
  (etaleTatePresheafStalkIso X (m + 1) p k).toLinearEquiv.trans
    (TateTensorPowerCoordinates.coords (rationalEtaleStalkCoordinate m hζ) k)

/-- The character on each Tate stalk is the corresponding power of the
actual restricted cyclotomic character. -/
theorem rationalEtaleTateCoordinate_restricted_action {K : FiniteSubfield}
    (S : Set (HeightOneSpectrum (𝓞 K.1))) [Fact (m + 1).Prime]
    (hS : ∀ w : HeightOneSpectrum (𝓞 K.1), ((m + 1 : ℕ) : 𝓞 K.1) ∈ w.asIdeal → w ∈ S)
    {ζ : ℚ̄} (hζ : IsPrimitiveRoot ζ (m + 1))
    (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (σS : galUnramifiedOutside K.1 ℚ̄ S)
    (hσ : ∀ x : maxUnramifiedOutside K.1 ℚ̄ S, (σS x : ℚ̄) = σ (x : ℚ̄))
    (k : ℕ) (z : ((p).presheafFiber (A := MR)).obj (T k)) :
    rationalEtaleTateCoordinate m hζ k
        (((rationalEtalePointAction m σ).presheafFiber (A := MR)).app (T k) z) =
      (gsCyclotomicResidue S (m + 1) hS σS).val ^ k * rationalEtaleTateCoordinate m hζ k z := by
  let e := etaleTatePresheafStalkIso X (m + 1) p k
  let c := TateTensorPowerCoordinates.coords (rationalEtaleStalkCoordinate m hζ) k
  let f := ((rationalEtalePointAction m σ).presheafFiber (A := MR)).app M
  have hEq := etaleTatePresheafStalkIso_action X (m + 1) p (rationalEtalePointAction m σ) k
  have hAt := congrArg (fun g : ((p).presheafFiber (A := MR)).obj (T k) ⟶ _ => g z) hEq
  change c (e.hom (((rationalEtalePointAction m σ).presheafFiber (A := MR)).app (T k) z)) = _
  change e.hom (((rationalEtalePointAction m σ).presheafFiber (A := MR)).app (T k) z) =
    TateTensorPowerCoordinates.tensorAction f.hom k (e.hom z) at hAt
  rw [hAt]
  apply TateTensorPowerCoordinates.coords_tensorAction
  intro v
  change rationalEtaleStalkCoordinate m hζ (f v) = _
  rw [show f = rationalEtaleRootStalkAction m σ from (rationalEtaleRootStalkAction_eq_pointAction m σ).symm]
  exact rationalEtaleStalkCoordinate_restricted_action S m hS hζ σ σS hσ v

#print axioms rationalEtaleRootStalkAction_eq_pointAction
#print axioms rationalEtaleTateCoordinate_restricted_action

end

end K124
