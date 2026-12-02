import EtaleConstantComparison
import CyclotomicOfficialKummerEigen
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.PullbackComposition

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
noncomputable section
namespace K124
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

theorem restriction_eq_abstractPullback {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) (i : ℕ) (x : F.H i) :
    etaleCohomologyRestrictionMap.{0,0,1} f F i x =
    etaleCohomologyPullback f ((smallEtalePullbackAbIsoEtaleAbelianInverseImage f).hom.app F) i x := by
  let Z := AddCommGrpCat.of (ULift.{1} ℤ)
  let α := smallEtalePullbackAbIsoEtaleAbelianInverseImage f
  let c := constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}
  have h := etalePullbackConstant_agreement f Z
  have hd : ((etaleAbelianInverseImageConstantIso.{0,0} f).app Z).inv ≫
      α.inv.app (c.obj Z) ≫ (smallEtalePullbackAbConstantIso f).hom.app Z = 𝟙 _ := by
    rw [← h]
    simp only [← Category.assoc, Iso.app_inv]
    simp [Category.assoc]
  rw [etaleCohomologyRestrictionMap_eq_mk₀_comp_etaleCohomologyPullback, hd]
  exact CategoryTheory.Abelian.Ext.mk₀_id_comp _

/-- Equality for the actual Stacks pullback map, with no residual automorphism
on the constant source of Ext. -/
theorem integerTate63RestrictionToKummer_standardEigen (ℓ : ℕ) [Fact ℓ.Prime] (u : (ZMod ℓ)ˣ)
    (x : integerEtaleH2Twist63 ℓ) :
    rootsOfUnityPullbackMap.{0,0,1} (primeCyclotomicDeck ℓ u).hom ℓ 2 (integerTate63RestrictionToKummer ℓ x) =
      (((u⁻¹)^62 : (ZMod ℓ)ˣ) : ZMod ℓ).val • integerTate63RestrictionToKummer ℓ x := by
  rw [rootsOfUnityPullbackMap_apply, restriction_eq_abstractPullback, Sheaf.H.map_apply,
     etaleCohomologyPullback_comp_mk₀]
  exact integerTate63RestrictionToKummer_officialEigen ℓ u x

#print axioms restriction_eq_abstractPullback
#print axioms integerTate63RestrictionToKummer_standardEigen
end K124
