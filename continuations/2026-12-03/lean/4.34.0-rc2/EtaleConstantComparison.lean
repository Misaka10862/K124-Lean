import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.CohomologyPullbackRestrictionMap
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ConstantSheafInverseImage
import StacksFrontier.CategoryTheory.Adjunction.Mates

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf
noncomputable section
namespace K124
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

/-- Both inverse image models use the same normalization on the constant sheaf:
they send its canonical section at the final étale object to that same section. -/
theorem etalePullbackConstant_agreement {X Y : Scheme.{0}} (f : Y ⟶ X) (A : AddCommGrpCat.{1}) :
    (smallEtalePullbackAbIsoEtaleAbelianInverseImage f).hom.app ((constantSheaf X.smallEtaleTopology _).obj A) ≫
      (etaleAbelianInverseImageConstantIso.{0,0} f).hom.app A =
        (smallEtalePullbackAbConstantIso f).hom.app A := by
  let a := smallEtaleConstantAdj X
  let b := smallEtaleAdjunctionAb f
  let c := etaleAbelianInverseImageDirectImageAdj.{0,0} f
  let Yconst := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj A
  let S := constantSheafSection Y.smallEtaleTopology AddCommGrpCat.{1} A
    ((smallEtaleBaseChange f).obj (etaleSiteTerminal X))
  have hsec : (smallEtaleConstantAdj Y).unit.app A ≫ (smallEtalePushforwardAbΓIso f).inv.app Yconst = S := by
    apply (cancel_mono ((smallEtalePushforwardAbΓIso f).hom.app Yconst)).1
    calc
      _ = (smallEtaleConstantAdj Y).unit.app A := by
        rw [Category.assoc, Iso.inv_hom_id_app]
        exact Category.comp_id _
      _ = S ≫ (smallEtalePushforwardAbΓIso f).hom.app Yconst := by
        rw [smallEtalePushforwardAbΓIso_hom_app]
        exact (constantSheafAdj_unit_app_eq _ _ _ _).trans
          (constantSheafSection_restrict _ _ A ((smallEtaleBaseChangeFinalIsTerminal f).from (Scheme.Etale.mk (𝟙 Y)))).symm
  apply ((a.comp b).homEquiv A Yconst).injective
  calc
    _ = (a.comp c).homEquiv A Yconst ((etaleAbelianInverseImageConstantIso.{0,0} f).hom.app A) := by
      rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
      apply congrArg (a.homEquiv _ _)
      exact Adjunction.homEquiv_leftAdjointUniq_hom_app_comp b c _
    _ = S := homEquiv_etaleAbelianInverseImageConstantIso.{0,0} f A
    _ = _ := by
      rw [Adjunction.homEquiv_unit]
      exact hsec.symm.trans
        (unit_conjugateEquiv_symm (smallEtaleConstantAdj Y) (a.comp b) (smallEtalePushforwardAbΓIso f).inv A)

#print axioms etalePullbackConstant_agreement
end K124
