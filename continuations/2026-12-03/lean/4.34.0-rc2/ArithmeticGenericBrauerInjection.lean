import AdjunctionLerayEdge
import ArithmeticDivisorH2Injection
import GenericPointMultiplicativeR1
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedGeometricStalkSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.InverseImage

noncomputable section
universe u
namespace K124.Purity
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology

/-- The absolute Leray edge in the project's Ext pullback model. -/
theorem lerayPullback_H2_injective {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : Sheaf Y.smallEtaleTopology Ab.{u+1})
    (hM : IsZero (((smallEtalePushforwardAb f).rightDerived 1).obj M)) :
    Function.Injective (etaleCohomologyPullback f ((smallEtaleAdjunctionAb f).counit.app M) 2) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  let S := injectiveHullSeq M
  have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under M))
  have : Injective ((smallEtalePushforwardAb f).obj S.X₂) := inferInstance
  apply degreeTwoEdge_zero_of_shortExact (smallEtaleAdjunctionAb f) (injectiveHullSeq_shortExact M)
    (shortExact_map_injectiveHullSeq f M hM) x
  let e := (smallEtalePullbackAbConstantIso f).app (AddCommGrpCat.of (ULift.{u+1} ℤ))
  let v := (x.mapExactFunctor (smallEtalePullbackAb f)).comp
    (Ext.mk₀ ((smallEtaleAdjunctionAb f).counit.app M)) (add_zero 2)
  change (Ext.mk₀ e.inv).comp v (zero_add 2) = 0 at hx
  have := congrArg (fun t => (Ext.mk₀ e.hom).comp t (zero_add 2)) hx
  simpa only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_zero] using this

theorem officialGmComparison_is_counit {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (smallEtalePullbackAbIsoEtaleAbelianInverseImage f).hom.app
        (Stacks.Kummer.multiplicativeSheaf.{u,u+1} X) ≫
        Stacks.Kummer.multiplicativeInverseImageComparison.{u,u+1} f =
      (smallEtalePullbackAb f).map (multiplicativeDirectImageComparison.{u,u+1} f) ≫
        (smallEtaleAdjunctionAb f).counit.app _ := by
  let a := smallEtaleAdjunctionAb f
  let b := etaleAbelianInverseImageDirectImageAdj.{u,u+1} f
  let i := a.leftAdjointUniq b
  let t := multiplicativeDirectImageComparison.{u,u+1} f
  change i.hom.app _ ≫ (b.homEquiv _ _).symm t = _
  rw [Adjunction.homEquiv_counit, ← Category.assoc, ← i.hom.naturality t,
    Category.assoc]
  exact congrArg (fun z => (smallEtalePullbackAb f).map t ≫ z)
    (Adjunction.leftAdjointUniq_hom_app_counit a b (Stacks.Kummer.multiplicativeSheaf.{u,u+1} Y))

theorem arithmeticGenericPoint_Brauer_injective (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X]
    [IsNormal X] [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
    (hdim : topologicalKrullDim X = 1) :
    Function.Injective (etaleCohomologyPullback (genericPointInclusion X)
      ((smallEtalePullbackAbIsoEtaleAbelianInverseImage (genericPointInclusion X)).hom.app
        (Stacks.Kummer.multiplicativeSheaf.{u,u+1} X) ≫
        Stacks.Kummer.multiplicativeInverseImageComparison.{u,u+1} (genericPointInclusion X)) 2) := by
  let j := genericPointInclusion X
  let M := Stacks.Kummer.multiplicativeSheaf.{u,u+1} (Spec X.functionField)
  have hM : IsZero (((smallEtalePushforwardAb j).rightDerived 1).obj M) :=
    isZero_rightDerived_etaleAbelianDirectImage_multiplicativeSheaf_of_field _ j 1 (by decide)
      (fun L _ _ _ _ => AlgebraicGeometry.subsingleton_sheafH_multiplicativeSheaf_one L)
  intro x y hxy
  apply genericDirectImage_H2_injective X hdim
  apply lerayPullback_H2_injective j M hM
  rw [officialGmComparison_is_counit] at hxy
  exact (etaleCohomologyPullback_mk₀_comp j _ _ 2 x).trans
    (hxy.trans (etaleCohomologyPullback_mk₀_comp j _ _ 2 y).symm)

#print axioms officialGmComparison_is_counit
#print axioms lerayPullback_H2_injective
#print axioms arithmeticGenericPoint_Brauer_injective
end K124.Purity
end
