import StacksUnitDirectImage
import Mathlib.Algebra.Category.Grp.FilteredColimits
import FieldComparisonNaturality
open AlgebraicGeometry CategoryTheory Limits Opposite
open Stacks.Kummer
universe u v w
noncomputable section
namespace Stacks.Topology
noncomputable def lanCompEvaluationIsoColim.{s₁, s₂, s₃, x₁, x₂, x₃}
    {A : Type x₁} [Category.{s₁} A] {D : Type x₂} [Category.{s₂} D]
    (E : Type x₃) [Category.{s₃} E] (F : A ⥤ D) (X : D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow F X) E] :
    F.lan ⋙ (evaluation D E).obj X ≅
      (Functor.whiskeringLeft _ _ E).obj (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents
    (fun G => F.leftKanExtensionObjIsoColimit G X)
    (fun {G₁ G₂} φ => by
      apply (F.isPointwiseLeftKanExtensionLeftKanExtensionUnit G₁ X).hom_ext
      intro T
      simp [Functor.lan])
end Stacks.Topology
namespace Stacks.EtaleCohomology
abbrev etaleAbelianInverseImage {X Y : Scheme.{u}} (i : Y ⟶ X)
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}] :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{max (u + 1) v} :=
  Functor.sheafPullbackConstruction.sheafPullback
    (smallEtaleBaseChange i) AddCommGrpCat.{max (u + 1) v}
    X.smallEtaleTopology Y.smallEtaleTopology

section InverseImage

variable {X Y : Scheme.{u}} (i : Y ⟶ X)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}]

/-- Étale inverse image on abelian sheaves is left exact. The Kan extension is computed
pointwise as a colimit over a filtered costructured-arrow category, and the forgetful functor
from abelian groups preserves such filtered colimits, so the colimit functor is left exact;
sheafification is left exact in general. -/
instance etaleAbelianInverseImage_preservesFiniteLimits :
    PreservesFiniteLimits (etaleAbelianInverseImage.{u, v} i) := by
  let G := smallEtaleBaseChange i
  have : PreservesFiniteLimits
      (G.op.lan : (X.Etaleᵒᵖ ⥤ AddCommGrpCat.{max (u + 1) v}) ⥤ _) := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{max (u + 1) v}
    intro J _ _
    apply preservesLimitsOfShape_of_evaluation _ J
    intro K
    have : IsFiltered (CostructuredArrow G.op K) :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence G K.unop)
    have : PreservesFilteredColimitsOfSize.{u, u + 1}
        (forget AddCommGrpCat.{max (u + 1) v}) :=
      preservesFilteredColimitsOfSize_of_univLE.{max (u + 1) v, max (u + 1) v, u, u + 1} _
    have : PreservesFiniteLimits
        (colim : (CostructuredArrow G.op K ⥤ AddCommGrpCat.{max (u + 1) v}) ⥤ _) := by
      infer_instance
    exact preservesLimitsOfShape_of_natIso
      (Stacks.Topology.lanCompEvaluationIsoColim
        AddCommGrpCat.{max (u + 1) v} G.op K).symm
  infer_instance

/-- Étale inverse image on abelian sheaves is a left adjoint, with right adjoint the direct
image. -/
instance etaleAbelianInverseImage_isLeftAdjoint :
    (etaleAbelianInverseImage.{u, v} i).IsLeftAdjoint :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (smallEtaleBaseChange i) _ _ _).isLeftAdjoint

/-- Étale inverse image on abelian sheaves is additive, since it preserves binary products. -/
instance etaleAbelianInverseImage_additive :
    (etaleAbelianInverseImage.{u, v} i).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Inverse image carries the constant sheaf on an abelian group to the constant sheaf on that
group. There is no choice in the identification: both functors are left adjoint to evaluation at
the final object of the relevant site, and base change carries the final object to the final
object. -/
def etaleAbelianInverseImageConstantIso :
    constantSheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v} ⋙
        etaleAbelianInverseImage.{u, v} i ≅
      constantSheaf Y.smallEtaleTopology AddCommGrpCat.{max (u + 1) v} := by
  letI : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    (HasRingHomProperty.isMultiplicative RingHom.Etale.stableUnderComposition
      RingHom.Etale.containsIdentities :
        MorphismProperty.IsMultiplicative
          (@Etale : MorphismProperty Scheme.{u})).toContainsIdentities
  let T : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)
  let hT : IsTerminal T := MorphismProperty.Over.mkIdTerminal _ _
  let hGT : IsTerminal ((smallEtaleBaseChange i).obj T) := by
    exact hT.isTerminalObj (smallEtaleBaseChange i) T
  exact ((constantSheafAdj _ _ hT).comp
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
      (smallEtaleBaseChange i) _ _ _)).leftAdjointUniq
        (constantSheafAdj _ _ hGT)

end InverseImage

/-- The canonical map on étale cohomology induced by inverse image along a morphism of schemes:
apply the exact inverse-image functor to an `Ext` class out of the constant sheaf `ℤ`, then
identify the inverse image of that constant sheaf with the constant sheaf on the target. -/
noncomputable def etaleCohomologyRestrictionMap
    {X Y : Scheme.{u}} (i : Y ⟶ X)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}]
    [HasExt.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v})]
    [HasExt.{w} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{max (u + 1) v})]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (q : ℕ) :
    Sheaf.H.{w} F q →+
      Sheaf.H.{w}
        ((Functor.sheafPullbackConstruction.sheafPullback
          (smallEtaleBaseChange i) AddCommGrpCat.{max (u + 1) v}
          X.smallEtaleTopology Y.smallEtaleTopology).obj F) q :=
  ((Abelian.Ext.mk₀
      ((etaleAbelianInverseImageConstantIso.{u, v} i).app (AddCommGrpCat.of (ULift ℤ))).inv).precomp
        ((etaleAbelianInverseImage.{u, v} i).obj F) (Nat.zero_add q)).comp
    ((etaleAbelianInverseImage.{u, v} i).mapExtAddHom
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}).obj
        (AddCommGrpCat.of (ULift ℤ))) F q)
variable {X Y : Scheme.{u}} (i : Y ⟶ X)
def etaleAbelianInverseImageDirectImageAdj
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}] :
    etaleAbelianInverseImage.{u, v} i ⊣ etaleAbelianDirectImage.{u, v} i :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
end Stacks.EtaleCohomology
namespace Stacks.Kummer
open Stacks.EtaleCohomology
variable {X Y : Scheme.{u}} (π : X ⟶ Y)
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
def multiplicativeInverseImageComparison :
    (etaleAbelianInverseImage.{u, 0} π).obj (multiplicativeSheaf.{u, 0} Y) ⟶
      multiplicativeSheaf.{u, 0} X :=
  ((etaleAbelianInverseImageDirectImageAdj.{u, 0} π).homEquiv
    (multiplicativeSheaf.{u, 0} Y) (multiplicativeSheaf.{u, 0} X)).symm
    (multiplicativeDirectImageComparison.{u, 0} π)

/-- The transpose of the comparison on `𝐆_m` is the direct-image comparison. -/
theorem multiplicativeInverseImageComparison_transpose :
    (etaleAbelianInverseImageDirectImageAdj.{u, 0} π).homEquiv
        (multiplicativeSheaf.{u, 0} Y) (multiplicativeSheaf.{u, 0} X)
        (multiplicativeInverseImageComparison π) =
      multiplicativeDirectImageComparison.{u, 0} π :=
  Equiv.apply_symm_apply _ _
end Stacks.Kummer

#print axioms Stacks.EtaleCohomology.etaleCohomologyRestrictionMap
#print axioms Stacks.Kummer.multiplicativeInverseImageComparison
