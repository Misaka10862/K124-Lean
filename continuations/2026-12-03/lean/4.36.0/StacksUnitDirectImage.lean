import Native436SmallEtaleCoefficients
import FieldComparisonNaturality
open AlgebraicGeometry CategoryTheory Limits Opposite
open Stacks.Kummer
universe u v w
noncomputable section
namespace Stacks.EtaleCohomology
def smallEtaleBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y) : Y.Etale ⥤ X.Etale :=
  letI : MorphismProperty.HasPullbacksAlong
      (@Etale : MorphismProperty Scheme.{u}) f := ⟨fun _ _ ↦ inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong
      (@Etale : MorphismProperty Scheme.{u}) f :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{u}) ⊤ f

instance {X Y : Scheme.{u}} (f : X ⟶ Y) : (smallEtaleBaseChange f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology :=
  inferInstanceAs ((_root_.EtaleCohomology.etaleBaseChange f).IsContinuous _ _)
instance {X Y : Scheme.{u}} (f : X ⟶ Y) : PreservesFiniteLimits (smallEtaleBaseChange f) :=
  inferInstanceAs (PreservesFiniteLimits (_root_.EtaleCohomology.etaleBaseChange f))
instance {X Y : Scheme.{u}} (f : X ⟶ Y) : RepresentablyFlat (smallEtaleBaseChange f) := flat_of_preservesFiniteLimits _
variable {X Y : Scheme.{u}} (i : Y ⟶ X)
abbrev etaleAbelianDirectImage :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{max (u + 1) v} ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v} :=
  (smallEtaleBaseChange i).sheafPushforwardContinuous
    AddCommGrpCat.{max (u + 1) v} X.smallEtaleTopology Y.smallEtaleTopology
def globalUnitsAdditive : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{max (u + 1) v} :=
  Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
    commGroupAddCommGroupEquivalence.functor ⋙ AddCommGrpCat.uliftFunctor.{max (u + 1) v, u}
def smallEtaleBaseChangeProjection :
    smallEtaleBaseChange i ⋙ Scheme.Etale.forget Y ⋙ CategoryTheory.Over.forget Y ⟶
      Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X where
  app U := pullback.fst U.hom i
  naturality U V g := by
    change ((smallEtaleBaseChange i).map g).left ≫ pullback.fst V.hom i =
      pullback.fst U.hom i ≫ g.left
    exact pullback.lift_fst _ _ _

/-- **The comparison morphism `𝐆_{m,X} ⟶ i_* 𝐆_{m,Y}`**: an invertible global function on an
étale `X`-scheme `U` restricts to an invertible global function on `U ×_X Y`, which is a section
of `i_* 𝐆_{m,Y}` over `U`. Along the inclusion of the generic point of an irreducible scheme this
is the first map of the divisor sequence of Stacks 03RM. -/
def multiplicativeDirectImageComparison :
    Stacks.Kummer.multiplicativeSheaf.{u, v} X ⟶
      (etaleAbelianDirectImage.{u, v} i).obj (Stacks.Kummer.multiplicativeSheaf.{u, v} Y) :=
  ⟨Functor.whiskerRight (NatTrans.op (smallEtaleBaseChangeProjection i))
    globalUnitsAdditive.{u, v}⟩

end Stacks.EtaleCohomology

namespace K124.Native436
open Stacks.EtaleCohomology Stacks.Sheaves.UniverseLift EtaleCohomology
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def directImageLift :
    etaleAbelianPushforward f ⋙ uliftSheafFunctor.{u+1,u} Y.smallEtaleTopology ≅
      uliftSheafFunctor.{u+1,u} X.smallEtaleTopology ⋙ etaleAbelianDirectImage.{u,0} f :=
  Iso.refl _

def unitLift (X : Scheme.{u}) :
    multiplicativeSheaf.{u,0} X ≅ (uliftSheafFunctor.{u+1,u} X.smallEtaleTopology).obj
      (etaleMultiplicativeGroupSheaf X) :=
  eqToIso (stacksUnitsSheaf_eq_lift X)

/-- Compatibility on the actual projection from every étale base change. -/
theorem units_directImage_lift :
    (unitLift Y).hom ≫
      (uliftSheafFunctor.{u+1,u} Y.smallEtaleTopology).map (etaleMultiplicativeGroupToPushforward f) ≫
        (directImageLift f).hom.app (etaleMultiplicativeGroupSheaf X) =
      multiplicativeDirectImageComparison.{u,0} f ≫ (etaleAbelianDirectImage.{u,0} f).map (unitLift X).hom := by
  ext V x
  rfl

#print axioms directImageLift
#print axioms units_directImage_lift
end K124.Native436
