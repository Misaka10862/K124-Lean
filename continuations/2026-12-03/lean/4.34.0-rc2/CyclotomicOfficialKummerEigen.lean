import CyclotomicKummerImageEigen
import KummerRestrictionOfficial
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
noncomputable section
namespace K124

/-- The genuine Kummer sequence coefficient pullback acts on the restricted
degree-two classes through the (-62)-nd power of the cyclotomic character. -/
theorem integerTate63RestrictionToKummer_officialEigen (ℓ : ℕ) [Fact ℓ.Prime] (u : (ZMod ℓ)ˣ)
    (x : integerEtaleH2Twist63 ℓ) :
    let d := (primeCyclotomicDeck ℓ u).hom
    etaleCohomologyPullback d
      ((smallEtalePullbackAbIsoEtaleAbelianInverseImage d).hom.app _ ≫
        Stacks.Kummer.rootsOfUnityInverseImageComparison.{0,0} d ℓ)
      2 (integerTate63RestrictionToKummer ℓ x) =
        (((u⁻¹)^62 : (ZMod ℓ)ˣ) : ZMod ℓ).val • integerTate63RestrictionToKummer ℓ x :=
  (congrArg (fun m => etaleCohomologyPullback (primeCyclotomicDeck ℓ u).hom m 2
      (integerTate63RestrictionToKummer ℓ x)) (cyclotomicKummerDeckMap_eq_official ℓ u)).symm.trans
    (integerTate63RestrictionToKummer_eigen ℓ u x)

#print axioms integerTate63RestrictionToKummer_officialEigen
end K124
end
