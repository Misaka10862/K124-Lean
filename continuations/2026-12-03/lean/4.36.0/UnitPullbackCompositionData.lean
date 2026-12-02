import OriginalFieldDetection436
import Mathlib.CategoryTheory.Adjunction.CompositionIso
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open Stacks.Kummer
universe u v w w'
noncomputable section
namespace Stacks.EtaleCohomology
set_option maxHeartbeats 1600000
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

def smallEtaleBaseChangeComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleBaseChange (f ≫ g) ≅
      smallEtaleBaseChange g ⋙ smallEtaleBaseChange f := by
  letI : MorphismProperty.HasPullbacksAlong
      (@Etale : MorphismProperty Scheme.{u}) f := ⟨fun _ _ ↦ inferInstance⟩
  letI : MorphismProperty.HasPullbacksAlong
      (@Etale : MorphismProperty Scheme.{u}) g := ⟨fun _ _ ↦ inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong
      (@Etale : MorphismProperty Scheme.{u}) f :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong
      (@Etale : MorphismProperty Scheme.{u}) g :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  exact MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g

lemma smallEtaleHasPullbacksAlong {W X : Scheme.{u}} (f : W ⟶ X) :
    MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- Étale morphisms are stable under base change along any morphism of schemes. -/
lemma smallEtaleIsStableUnderBaseChangeAlong {W X : Scheme.{u}} (f : W ⟶ X) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩

/-- Base change along a composite, with the composite named. -/
def smallEtaleBaseChangeComp' {W X Y : Scheme.{u}} (f : W ⟶ X) (g : X ⟶ Y) (fg : W ⟶ Y)
    (hfg : fg = f ≫ g) :
    smallEtaleBaseChange fg ≅ smallEtaleBaseChange g ⋙ smallEtaleBaseChange f :=
  eqToIso (congrArg (fun m : W ⟶ Y => smallEtaleBaseChange m) hfg) ≪≫
    smallEtaleBaseChangeComp f g

lemma smallEtaleBaseChangeComp'_fst_fst {W X Y : Scheme.{u}} (f : W ⟶ X) (g : X ⟶ Y)
    (fg : W ⟶ Y) (hfg : fg = f ≫ g) (U : Y.Etale) :
    ((smallEtaleBaseChangeComp' f g fg hfg).hom.app U).left ≫
        pullback.fst ((smallEtaleBaseChange g).obj U).hom f ≫ pullback.fst U.hom g =
      pullback.fst U.hom fg := by
  subst hfg
  let := smallEtaleHasPullbacksAlong f
  let := smallEtaleHasPullbacksAlong g
  let := smallEtaleIsStableUnderBaseChangeAlong f
  let := smallEtaleIsStableUnderBaseChangeAlong g
  exact MorphismProperty.Over.pullbackComp_left_fst_fst
    (P := (@Etale : MorphismProperty Scheme.{u})) (Q := ⊤) f g U

abbrev smallEtalePushforward {X Y : Scheme.{u}} (f : X ⟶ Y) (A : Type w)
    [Category.{w'} A] :
    Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology Y) A :=
  (smallEtaleBaseChange f).sheafPushforwardContinuous A (smallEtaleTopology Y)
    (smallEtaleTopology X)

/-- The direct image along a composite is the composite of the direct images, with the composite
named. -/
def smallEtalePushforwardComp' {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (hfg : fg = f ≫ g) (A : Type w) [Category.{w'} A] :
    smallEtalePushforward f A ⋙ smallEtalePushforward g A ≅ smallEtalePushforward fg A :=
  Functor.sheafPushforwardContinuousComp' (smallEtaleBaseChangeComp' f g fg hfg).symm A _ _ _

private lemma etaleCompLeft {Z : Scheme.{u}} {A B C : Z.Etale} (q : A ⟶ B) (r : B ⟶ C) :
    (q ≫ r).left = q.left ≫ r.left := rfl

/-- The identity of the small étale site is the identity on the underlying scheme. -/
private lemma etaleIdLeft {Z : Scheme.{u}} (A : Z.Etale) :
    (𝟙 A : A ⟶ A).left = 𝟙 A.left := rfl

/-- The first projection of the inverse of the base-change comparison for a composite: the two
projections of the iterated base change.  This is
`Stacks.EtaleCohomology.smallEtaleBaseChangeComp'_fst_fst` read through the isomorphism. -/
lemma smallEtaleBaseChangeComp'_inv_fst {W X Y : Scheme.{u}} (f : W ⟶ X) (g : X ⟶ Y)
    (fg : W ⟶ Y) (hfg : fg = f ≫ g) (U : Y.Etale) :
    ((smallEtaleBaseChangeComp' f g fg hfg).inv.app U).left ≫ pullback.fst U.hom fg =
      pullback.fst ((smallEtaleBaseChange g).obj U).hom f ≫ pullback.fst U.hom g := by
  rw [← smallEtaleBaseChangeComp'_fst_fst f g fg hfg U, ← Category.assoc, ← etaleCompLeft,
    (smallEtaleBaseChangeComp' f g fg hfg).inv_hom_id_app, etaleIdLeft]
  exact Category.id_comp _

section
variable {X Y Z : Scheme.{u}}
def etaleAbelianDirectImageCompIso' (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (hfg : fg = f ≫ g) :
    etaleAbelianDirectImage.{u, 0} f ⋙ etaleAbelianDirectImage.{u, 0} g ≅
      etaleAbelianDirectImage.{u, 0} fg :=
  smallEtalePushforwardComp' f g fg hfg AddCommGrpCat.{u + 1}

/-- The composition isomorphism `(fg)^{-1} ≅ g^{-1} ⋙ f^{-1}` for inverse image of abelian
sheaves on the small étale sites, with the composite `fg` carried as a named morphism.  It is the
isomorphism of left adjoints attached to
`Stacks.EtaleCohomology.etaleAbelianDirectImageCompIso'`. -/
def etaleAbelianInverseImageCompIso' (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (hfg : fg = f ≫ g) :
    etaleAbelianInverseImage.{u, 0} fg ≅
      etaleAbelianInverseImage.{u, 0} g ⋙ etaleAbelianInverseImage.{u, 0} f :=
  (Adjunction.leftAdjointCompIso (etaleAbelianInverseImageDirectImageAdj.{u, 0} g)
    (etaleAbelianInverseImageDirectImageAdj.{u, 0} f)
    (etaleAbelianInverseImageDirectImageAdj.{u, 0} fg)
    (etaleAbelianDirectImageCompIso'.{u} f g fg hfg)).symm

theorem etaleAbelianDirectImageCompIso'_inv_app_hom_app (f : Z ⟶ Y) (g : Y ⟶ X)
    (fg : Z ⟶ X) (hfg : fg = f ≫ g)
    (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) (U : (X.Etale)ᵒᵖ) :
    ((etaleAbelianDirectImageCompIso'.{u} f g fg hfg).inv.app F).hom.app U =
      F.obj.map (op ((smallEtaleBaseChangeComp' f g fg hfg).inv.app U.unop)) :=
  Category.comp_id _

variable (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (hfg : fg = f ≫ g)
theorem conjugateEquiv_etaleAbelianInverseImageCompIso'_inv :
    conjugateEquiv (etaleAbelianInverseImageDirectImageAdj.{u, 0} fg)
        ((etaleAbelianInverseImageDirectImageAdj.{u, 0} g).comp
          (etaleAbelianInverseImageDirectImageAdj.{u, 0} f))
        (etaleAbelianInverseImageCompIso'.{u} f g fg hfg).inv =
      (etaleAbelianDirectImageCompIso'.{u} f g fg hfg).inv := by
  rw [etaleAbelianInverseImageCompIso', Iso.symm_inv, Adjunction.leftAdjointCompIso]
  simp

end
variable {X Y Z : Scheme.{u}} (a : Y ⟶ X) (b : Z ⟶ Y) (ba : Z ⟶ X) (hba : ba = b ≫ a)
include hba in
theorem multiplicativeDirectImageComparison_comp :
    multiplicativeDirectImageComparison.{u, 0} a ≫
        (etaleAbelianDirectImage.{u, 0} a).map (multiplicativeDirectImageComparison.{u, 0} b) =
      multiplicativeDirectImageComparison.{u, 0} ba ≫
        (etaleAbelianDirectImageCompIso'.{u} b a ba hba).inv.app
          (multiplicativeSheaf.{u, 0} Z) := by
  ext V s
  obtain ⟨x, rfl⟩ := ofUnit_surjective.{u,0} (X := X) (U := V.unop) s
  have hfst := smallEtaleBaseChangeComp'_inv_fst b a ba hba V.unop
  show ofUnit.{u, 0} (Units.map
      (pullback.fst ((smallEtaleBaseChange a).obj V.unop).hom b).appTop.hom.toMonoidHom
      (Units.map (pullback.fst V.unop.hom a).appTop.hom.toMonoidHom x)) =
    ((etaleAbelianDirectImageCompIso'.{u} b a ba hba).inv.app
      (multiplicativeSheaf.{u, 0} Z)).hom.app V
        (ofUnit.{u, 0} (Units.map (pullback.fst V.unop.hom ba).appTop.hom.toMonoidHom x))
  rw [etaleAbelianDirectImageCompIso'_inv_app_hom_app.{u}]
  refine Eq.trans ?_ (map_ofUnit.{u, 0} _ _).symm
  congr 1
  ext
  have h2 := congrArg (fun f => f.appTop.hom (x : Γ((unop V).left, ⊤))) hfst
  exact h2.symm

include hba in
/-- **The comparison `π^{-1} 𝐆_m ⟶ 𝐆_m` for a composite**: taking the inverse image along `b`
of the comparison for `a` and then the comparison for `b` is the comparison for `b ≫ a`, read
through `(b ≫ a)^{-1} ≅ b^{-1} a^{-1}`. -/
theorem multiplicativeInverseImageComparison_comp :
    (etaleAbelianInverseImage.{u, 0} b).map (multiplicativeInverseImageComparison.{u} a) ≫
        multiplicativeInverseImageComparison.{u} b =
      (etaleAbelianInverseImageCompIso'.{u} b a ba hba).inv.app
          (multiplicativeSheaf.{u, 0} X) ≫
        multiplicativeInverseImageComparison.{u} ba := by
  have hconj := unit_conjugateEquiv (etaleAbelianInverseImageDirectImageAdj.{u, 0} ba)
    ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).comp
      (etaleAbelianInverseImageDirectImageAdj.{u, 0} b))
    (etaleAbelianInverseImageCompIso'.{u} b a ba hba).inv (multiplicativeSheaf.{u, 0} X)
  rw [conjugateEquiv_etaleAbelianInverseImageCompIso'_inv.{u} b a ba hba] at hconj
  apply (((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).comp
    (etaleAbelianInverseImageDirectImageAdj.{u, 0} b)).homEquiv _ _).injective
  have hL : ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).comp
        (etaleAbelianInverseImageDirectImageAdj.{u, 0} b)).homEquiv _ _
          ((etaleAbelianInverseImage.{u, 0} b).map
              (multiplicativeInverseImageComparison.{u} a) ≫
            multiplicativeInverseImageComparison.{u} b) =
      multiplicativeDirectImageComparison.{u, 0} a ≫
        (etaleAbelianDirectImage.{u, 0} a).map (multiplicativeDirectImageComparison.{u, 0} b) := by
    rw [Adjunction.comp_homEquiv]
    simp only [Equiv.trans_apply]
    rw [Adjunction.homEquiv_naturality_left, multiplicativeInverseImageComparison_transpose,
      Adjunction.homEquiv_naturality_right, multiplicativeInverseImageComparison_transpose]
  have hR : ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).comp
        (etaleAbelianInverseImageDirectImageAdj.{u, 0} b)).homEquiv _ _
          ((etaleAbelianInverseImageCompIso'.{u} b a ba hba).inv.app
              (multiplicativeSheaf.{u, 0} X) ≫
            multiplicativeInverseImageComparison.{u} ba) =
      multiplicativeDirectImageComparison.{u, 0} ba ≫
        (etaleAbelianDirectImageCompIso'.{u} b a ba hba).inv.app
          (multiplicativeSheaf.{u, 0} Z) := by
    have hnat := ((etaleAbelianDirectImageCompIso'.{u} b a ba hba).inv.naturality
      (multiplicativeInverseImageComparison.{u} ba)).symm
    conv_lhs => rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, ← hconj]
    rw [Category.assoc, hnat, ← Category.assoc, ← Adjunction.homEquiv_unit,
      multiplicativeInverseImageComparison_transpose]
  rw [hL, hR]
  exact multiplicativeDirectImageComparison_comp.{u} a b ba hba


#print axioms multiplicativeInverseImageComparison_comp
end Stacks.EtaleCohomology
