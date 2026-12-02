import EtaleUnitsKummer
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.MultiplicativeFirstCohomology
import StacksFrontier.AlgebraicGeometry.PicardUFD.Affine
import StacksFrontier.AlgebraicGeometry.PicardGroup.Scheme
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineCoordinateRing

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

/-- The units of the K124 Kummer complex are the multiplicative sheaf in the
Stacks theorem on the very same small étale site. -/
def etaleUnitsSheafIsoStacksGm (X : Scheme.{0}) :
    etaleUnitsSheaf X ≅ Stacks.Kummer.multiplicativeSheaf.{0,0} X := by
  exact (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}).mapIso
    (NatIso.ofComponents (fun U => Iso.refl _) (by intros; rfl)) ≪≫
    (sheafificationIso (Stacks.Kummer.multiplicativeSheaf.{0,0} X)).symm

def etaleUnitsH1AddEquivPicard (X : Scheme.{0}) :
    (etaleUnitsSheaf X).H 1 ≃+ Stacks.Picard.ofScheme X :=
  by
    let e : (etaleUnitsSheaf X).H 1 ≃+ (Stacks.Kummer.multiplicativeSheaf.{0,0} X).H 1 :=
      AlgebraicGeometry.SmallEtale.extPostcompIsoAddEquiv (etaleUnitsSheafIsoStacksGm X) 1
    exact e.trans (Stacks.Kummer.etaleH1MultiplicativeAddEquivPicard.{1,0,0} X)


theorem integerEtaleUnitsH1_subsingleton_of_ne_zero (ℓ : ℕ) (hℓ : ℓ ≠ 0) :
    Subsingleton ((etaleUnitsSheaf (integerPrimeInvertedSpec ℓ)).H 1) := by
  let R := Localization.Away (ℓ : ℤ)
  letI : IsDomain R := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero.mpr hℓ : (ℓ : ℤ) ≠ 0))
  letI : IsPrincipalIdealRing R := IsLocalization.isPrincipalIdealRing (Submonoid.powers (ℓ : ℤ))
  haveI : Subsingleton (Stacks.Picard.ofScheme (integerPrimeInvertedSpec ℓ)) := by
    apply Scheme.subsingleton_picardGroup
    intro L hL
    letI := hL
    exact Stacks.PicardUFD.isTrivial_of_isInvertible_spec_of_ufd R L
  exact (etaleUnitsH1AddEquivPicard (integerPrimeInvertedSpec ℓ)).injective.subsingleton

theorem integerEtaleUnitsH1_subsingleton (ℓ : ℕ) [Fact ℓ.Prime] :
    Subsingleton ((etaleUnitsSheaf (integerPrimeInvertedSpec ℓ)).H 1) :=
  integerEtaleUnitsH1_subsingleton_of_ne_zero ℓ (Fact.out : ℓ.Prime).ne_zero

#print axioms etaleUnitsH1AddEquivPicard
#print axioms integerEtaleUnitsH1_subsingleton
end K124
