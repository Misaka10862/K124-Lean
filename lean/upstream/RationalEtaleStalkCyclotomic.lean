import EtaleRootsStalkAction
import RootsOfUnityCyclicAction
import GsCyclotomicTwists62

/-! Identify the action on the rational geometric roots stalk with the residue cyclotomic character. -/

namespace K124

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain GroundTheory.ProfCoh GroundTheory.Global

noncomputable section

local notation "ℚ̄" => AlgebraicClosure ℚ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open private rationalCyclotomicResidue_primitiveRoot from GsCyclotomicTwists62
open private rootOrderIsUnit from RationalEtaleRootsPoint
attribute [local instance] rationalEtaleAlgebra

abbrev rationalEtaleRootStalk (m : ℕ) : ModuleCat (ZMod (m + 1)) :=
  ((Scheme.pointSmallEtale (rationalEtaleGeometricPoint (m + 1))).presheafFiber
    (A := ModuleCat (ZMod (m + 1)))).obj
      (etaleRootsPresheaf (integerPrimeInvertedSpec (m + 1)) (m + 1))

/-- The actual action on the rational geometric roots stalk. -/
def rationalEtaleRootStalkAction (m : ℕ) (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) :
    rationalEtaleRootStalk m ⟶ rationalEtaleRootStalk m :=
  affineRootsStalkAction (invertedIntegers (m + 1)) ℚ̄ m (rootOrderIsUnit m)
    (rationalGaloisAtEtalePoint (m + 1) σ)

/-- A primitive root makes the degree-one stalk into a rank-one residue module. -/
def rationalEtaleStalkCoordinate (m : ℕ) {ζ : ℚ̄} (hζ : IsPrimitiveRoot ζ (m + 1)) :
    rationalEtaleRootStalk m ≃ₗ[ZMod (m + 1)] ZMod (m + 1) :=
  (rationalEtaleRootsStalkEquiv m).trans (RootsOfUnityCyclicAction.coordsOfElement hζ)

theorem rationalEtaleStalkCoordinate_action (m : ℕ) [Fact (m + 1).Prime] {ζ : ℚ̄}
    (hζ : IsPrimitiveRoot ζ (m + 1)) (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (v : rationalEtaleRootStalk m) :
    rationalEtaleStalkCoordinate m hζ (rationalEtaleRootStalkAction m σ v) =
      (rationalCyclotomicResidue ℚ̄ (m + 1) σ).val * rationalEtaleStalkCoordinate m hζ v := by
  have h := affineRootsStalkAction_in_coordinates (invertedIntegers (m + 1)) ℚ̄
    m (rootOrderIsUnit m) (rationalGaloisAtEtalePoint (m + 1) σ) v
  let e := rationalEtaleRootsStalkEquiv m
  let c := RootsOfUnityCyclicAction.coordsOfElement hζ
  let u := (rationalCyclotomicResidue ℚ̄ (m + 1) σ).val
  change c (e (rationalEtaleRootStalkAction m σ v)) = u * c (e v)
  change e (rationalEtaleRootStalkAction m σ v) =
    RootsOfUnityCyclicAction.action (m + 1) σ.toRingEquiv (e v) at h
  rw [h]
  exact RootsOfUnityCyclicAction.degreeOneOfElement_modular hζ σ.toRingEquiv u
    (rationalCyclotomicResidue_primitiveRoot (m + 1) σ hζ) (e v)

theorem rationalEtaleStalkCoordinate_restricted_action {K : FiniteSubfield}
    (S : Set (HeightOneSpectrum (𝓞 K.1))) (m : ℕ) [Fact (m + 1).Prime]
    (hS : ∀ w : HeightOneSpectrum (𝓞 K.1), ((m + 1 : ℕ) : 𝓞 K.1) ∈ w.asIdeal → w ∈ S)
    {ζ : ℚ̄} (hζ : IsPrimitiveRoot ζ (m + 1))
    (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (σS : galUnramifiedOutside K.1 ℚ̄ S)
    (hσ : ∀ x : maxUnramifiedOutside K.1 ℚ̄ S, (σS x : ℚ̄) = σ (x : ℚ̄))
    (v : rationalEtaleRootStalk m) :
    rationalEtaleStalkCoordinate m hζ (rationalEtaleRootStalkAction m σ v) =
      (gsCyclotomicResidue S (m + 1) hS σS).val * rationalEtaleStalkCoordinate m hζ v := by
  rw [gsCyclotomicResidue_eq_rational S (m + 1) hS σ σS hσ]
  exact rationalEtaleStalkCoordinate_action m hζ σ v

#print axioms rationalEtaleStalkCoordinate_action
#print axioms rationalEtaleStalkCoordinate_restricted_action

end

end K124
