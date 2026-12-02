import FieldEtaleBrauer
import Nyll.EtaleCohomology.Classical.KummerPullback
import Nyll.EtaleCohomology.Classical.AbelianPullbackLocalSections
import Nyll.EtaleCohomology.Classical.FieldKummer

noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry EtaleCohomology
namespace K124

private abbrev bigUnits := FppfRepresentableGroupSchemeSheaf.GmAbelianSheaf.obj

private theorem unitAdjoint_local {X Y : Scheme.{u}} (f : Y ⟶ X)
    {V : X.Etale} {W : Y.Etale} (l : W.left ⟶ V.left) (h : l ≫ V.hom = W.hom ≫ f) :
    ((etaleAbelianPullbackPushforwardAdjunction f).homEquiv _ _
      (etaleMultiplicativeGroupPullback f)).hom.app (op V) ≫
        (etaleMultiplicativeGroupSheaf Y).obj.map (etaleBaseChangeLift f l h).op =
      bigUnits.map l.op := by
  rw [etaleMultiplicativeGroupPullback_adjunct]
  change bigUnits.map (pullback.fst V.hom f).op ≫
    bigUnits.map (pullback.lift l W.hom h).op = _
  rw [← bigUnits.map_comp, ← op_comp, pullback.lift_fst]

/-- The actual inverse-image map of the small étale unit sheaf, evaluated on any
commuting square of neighborhoods, is pullback of units by its top arrow. -/
theorem fieldUnitLocalSectionPullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    {V : X.Etale} {W : Y.Etale} (l : W.left ⟶ V.left) (h : l ≫ V.hom = W.hom ≫ f) :
    etaleAbelianPullbackLocalSectionMap f (etaleMultiplicativeGroupSheaf X) l h ≫
      (etaleMultiplicativeGroupPullback f).hom.app (op W) =
      FppfRepresentableGroupSchemeSheaf.GmAbelianSheaf.obj.map l.op :=
  (etaleAbelianPullbackLocalSectionMap_coeff f _ _ _ l h).trans (unitAdjoint_local f l h)

/-- For affine neighborhoods, the unit map induced by the geometric inverse image
agrees with the given ring homomorphism on the original section units. -/
theorem fieldUnitAffineLocalSectionPullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    {R S : CommRingCat.{u}} (j : R ⟶ S)
    (r : Spec R ⟶ X) (s : Spec S ⟶ Y) [Etale r] [Etale s]
    (h : Spec.map j ≫ r = s ≫ f)
    (x : (etaleMultiplicativeGroupSheaf X).obj.obj (op (Scheme.Etale.mk r))) :
    etaleMultiplicativeGroupSpecSectionsEquiv Y S s
      ((etaleMultiplicativeGroupPullback f).hom.app (op (Scheme.Etale.mk s))
        (etaleAbelianPullbackLocalSectionMap f (etaleMultiplicativeGroupSheaf X)
          (V := Scheme.Etale.mk r) (W := Scheme.Etale.mk s) (Spec.map j) h x)) =
      (Units.map j.hom.toMonoidHom).toAdditive
        (etaleMultiplicativeGroupSpecSectionsEquiv X R r x) := by
  have he := ConcreteCategory.congr_hom (fieldUnitLocalSectionPullback f
    (V := Scheme.Etale.mk r) (W := Scheme.Etale.mk s) (Spec.map j) h) x
  refine (congrArg (etaleMultiplicativeGroupSpecSectionsEquiv Y S s) he).trans ?_
  apply Additive.toMul.injective
  apply Units.ext
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality j)
    (etaleMultiplicativeGroupSectionsEquiv X (Scheme.Etale.mk r) x).toMul.val

/-- The original étale cohomology pullback on H⁰(Gm) acts on base-field units by
the specified embedding, including embeddings into completions. -/
theorem fieldUnitsH0Equiv_pullback {K L : Type u} [Field K] [Field L] (j : K →+* L)
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf (Spec (.of K))) 0) :
    fieldUnitsH0Equiv L (etaleMultiplicativeGroupCohomologyPullback
      (Spec.map (CommRingCat.ofHom j)) 0 a) =
      (Units.map j.toMonoidHom).toAdditive (fieldUnitsH0Equiv K a) := by
  let X := Spec (.of K)
  let Y := Spec (.of L)
  let f : Y ⟶ X := Spec.map (CommRingCat.ofHom j)
  let V := Scheme.Etale.mk (𝟙 X)
  let W := Scheme.Etale.mk (𝟙 Y)
  let τ (Z : Scheme.{u}) := MorphismProperty.Over.mkIdTerminal
    (show MorphismProperty Scheme.{u} from @Etale) Z
  have h : f ≫ V.hom = W.hom ≫ f := (Category.comp_id _).trans (Category.id_comp _).symm
  have he := etaleAbelianCohomologyPullbackCoeff_zero_local_sections f _ _
    (etaleMultiplicativeGroupPullback f) (V := V) (W := W) f h a
  have hV : (τ X).from V = 𝟙 V := (τ X).hom_ext _ _
  have hW : (τ Y).from W = 𝟙 W := (τ Y).hom_ext _ _
  dsimp only at he
  rw [hW, hV] at he
  let x := Sheaf.H.equiv₀ (etaleMultiplicativeGroupSheaf X) (τ X) a
  have hb := ConcreteCategory.congr_hom (unitAdjoint_local f (V := V) (W := W) f h) x
  refine (congrArg (etaleMultiplicativeGroupSpecSectionsEquiv Y (.of L) (𝟙 Y)) (he.trans hb)).trans ?_
  apply Additive.toMul.injective
  apply Units.ext
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom j))
    (etaleMultiplicativeGroupSectionsEquiv X V x).toMul.val

end K124
