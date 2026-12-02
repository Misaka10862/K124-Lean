import Nyll.EtaleCohomology.Classical.ConstantEtaleSections
import Nyll.EtaleCohomology.Classical.FieldEtaleDimensionShift
import FieldComparisonNaturality

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry EtaleCohomology
noncomputable section
universe u
namespace K124.CurvePurity
set_option maxRecDepth 11000
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

abbrev IntConst (K : Type u) [Field K] := (constantSheaf (Spec (.of K)).smallEtaleTopology
  AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
variable (K : Type u) [Field K]
private abbrev Stage := FiniteGaloisIntermediateField K (AlgebraicClosure K)
private abbrev W (E : Stage K) := finiteGaloisEtaleObject K E
private def pt (E : Stage K) : (W K E).left := (default : Spec (.of E))

private def coordinate (E : Stage K) :
    (finiteGaloisSectionDiagram K (IntConst K)).obj E →+ ℤ :=
  AddEquiv.ulift.toAddMonoidHom.comp ((Pi.evalAddMonoidHom _ (pt K E)).comp
    (fieldEtaleConstantAbelianSectionsAddEquiv_of_exists_iso_sigmaSpec K (W K E)
      (AddCommGrpCat.of (ULift.{u} ℤ))).toAddMonoidHom)

private theorem coord_injective (E : Stage K) : Function.Injective (coordinate K E) := by
  intro x y h
  apply (fieldEtaleConstantAbelianSectionsAddEquiv_of_exists_iso_sigmaSpec K (W K E)
    (AddCommGrpCat.of (ULift.{u} ℤ))).injective
  funext t
  have : Subsingleton (W K E).left := inferInstanceAs (Subsingleton (Spec (.of E)))
  rcases Subsingleton.elim t (pt K E) with rfl
  exact ULift.ext h

private theorem coord_map {E L : Stage K} (m : W K E ⟶ W K L)
    (x : (finiteGaloisSectionDiagram K (IntConst K)).obj L) :
    coordinate K E ((IntConst K).obj.map m.op x) = coordinate K L x := by
  let e := fieldEtaleConstantAbelianSectionsAddEquiv_of_exists_iso_sigmaSpec K (W K L)
    (AddCommGrpCat.of (ULift.{u} ℤ))
  have : Subsingleton (W K L).left := inferInstanceAs (Subsingleton (Spec (.of L)))
  exact congrArg ULift.down <| (fieldEtaleConstantAbelianSectionsAddEquiv_morphism_naturality
    K (W K E) (W K L) m _ x (pt K E)).trans
      (congrArg (e x) (Subsingleton.elim _ (pt K L)))

private def coordCone : Cocone (finiteGaloisSectionDiagram K (IntConst K)) where
  pt := AddCommGrpCat.of (ULift.{u} ℤ)
  ι :=
    { app := fun E => AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp (coordinate K E))
      naturality := fun {E L} m => by
        ext x
        exact ULift.ext (coord_map K ((finiteGaloisEtaleDiagram K).map m.op) x) }

def fieldConstantGermInt : finiteGaloisSectionColimit K (IntConst K) →+ ℤ :=
  AddEquiv.ulift.toAddMonoidHom.comp (colimit.desc _ (coordCone K)).hom

private theorem germ_stage (E : Stage K) (s : (finiteGaloisSectionDiagram K (IntConst K)).obj E) :
    fieldConstantGermInt K (finiteGaloisSectionColimitι K (IntConst K) E s) = coordinate K E s :=
  congrArg ULift.down (ConcreteCategory.congr_hom (colimit.ι_desc (coordCone K) E) s)

theorem fieldConstantGermInt_injective : Function.Injective (fieldConstantGermInt K) := by
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  obtain ⟨E,s,rfl⟩ := finiteGaloisSectionColimit_exists_stage K (IntConst K) a
  have h := coord_injective K E ((germ_stage K E s).symm.trans (ha.trans (map_zero _).symm))
  rw [h, map_zero]

theorem fieldConstantGermInt_invariant (σ : Gal(AlgebraicClosure K/K))
    (a : finiteGaloisSectionColimit K (IntConst K)) :
    fieldConstantGermInt K ((finiteGaloisSectionColimitTopRep K (IntConst K)).ρ σ a) =
    fieldConstantGermInt K a := by
  obtain ⟨E,s,rfl⟩ := finiteGaloisSectionColimit_exists_stage K (IntConst K) a
  have h := ConcreteCategory.congr_hom (finiteGaloisSectionColimitAction_ι K (IntConst K) σ E) s
  let d := (finiteEtaleInclusion (Spec (.of K))).map
    (MulOpposite.unop (EtaleFundamentalGroups.fieldGaloisToFiniteEtaleAutOpMulEquiv K E
      (AlgEquiv.restrictNormalHom E σ))).asIso.hom
  exact (congrArg (fieldConstantGermInt K) h).trans ((germ_stage K E _).trans
    ((coord_map K d s).trans (germ_stage K E s).symm))

#print axioms fieldConstantGermInt_injective
#print axioms fieldConstantGermInt_invariant
end K124.CurvePurity
