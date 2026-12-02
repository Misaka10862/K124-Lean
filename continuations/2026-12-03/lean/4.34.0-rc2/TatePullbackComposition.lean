import CyclotomicPullbackConstantTate
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.EtaleOverRestrictionComp

noncomputable section

namespace K124
open CategoryTheory AlgebraicGeometry Opposite Scheme.Etale
open Stacks.EtaleCohomology
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open private moduleUnderlying tatePresheafRestrictIso rootsPresheafRestrictIso resSite from CyclotomicPullbackConstantTate

private abbrev TP (X : Scheme.{0}) (p k : ℕ) :=
  etaleTatePresheaf X p k ⋙ moduleUnderlying p
private abbrev A {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] :=
  (smallEtaleAdjunctionAb f).leftAdjointUniq (etaleRestrictionAbelianDirectImageAdj.{0,0} f)
private abbrev presRes {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (p k : ℕ) :
    (smallEtaleCompose f).op ⋙ TP X p k ≅ TP Y p k :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (tatePresheafRestrictIso f p k) _
private abbrev J {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (p k : ℕ) :
    (etaleRestriction.{0,0} f).obj (etaleTateSheaf X p k) ≅ etaleTateSheaf Y p k :=
  (((smallEtaleCompose f).pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{1}
    Y.smallEtaleTopology X.smallEtaleTopology).app (TP X p k)).symm ≪≫
      (presheafToSheaf Y.smallEtaleTopology _).mapIso (presRes f p k)
private theorem decomp {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (p k : ℕ) :
    etalePullbackTateSheafIso f p k = (A f).app _ ≪≫ J f p k := rfl

private theorem jinv_on_generators {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (p k : ℕ) :
    toSheafify _ (TP Y p k) ≫ (J f p k).inv.hom =
      (presRes f p k).inv ≫ Functor.whiskerLeft (smallEtaleCompose f).op (toSheafify _ (TP X p k)) := by
  let G := smallEtaleCompose f
  let i := presRes f p k
  let E := G.pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{1}
    Y.smallEtaleTopology X.smallEtaleTopology
  change toSheafify _ _ ≫ sheafifyMap _ i.inv ≫ (E.hom.app _).hom = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    G.toSheafify_pullbackSheafificationCompatibility]

private theorem over_comparison {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :
    (smallEtalePullbackAbIsoEtaleOverRestriction (mk f)).hom.app F = (A f).hom.app F := by
  apply ((smallEtaleAdjunctionAb f).homEquiv F _).injective
  change (smallEtaleAdjunctionAb f).unit.app F ≫ (smallEtalePushforwardAb f).map (((smallEtaleAdjunctionAb f).leftAdjointUniq (etaleOverRestrictionAbAdj (mk f))).hom.app F) =
    (smallEtaleAdjunctionAb f).unit.app F ≫ (smallEtalePushforwardAb f).map (((smallEtaleAdjunctionAb f).leftAdjointUniq (etaleRestrictionAbelianDirectImageAdj.{0,0} f)).hom.app F)
  rw [Adjunction.unit_leftAdjointUniq_hom_app, Adjunction.unit_leftAdjointUniq_hom_app]
  apply Sheaf.hom_ext
  ext Z : 2
  change F.obj.map ((etaleOverCompositionAdj (mk f)).counit.app Z.unop).op =
    F.obj.map ((smallEtaleComposeBaseChangeAdj f).counit.app Z.unop).op
  congr 2


section
variable {T : Scheme.{0}} {W W' : T.Etale} (m : W' ⟶ W) (p k : ℕ)
local notation "g" => m.left
local notation "f" => W.hom
local notation "h" => W'.hom

private theorem restrict_succ_inv {X Y : Scheme.{0}} (a : Y ⟶ X) [Etale a]
    (p i : ℕ) (U : Y.Etale) :
    (tatePresheafRestrictIso a p (i+1)).inv.app (op U) =
    (tatePresheafRestrictIso a p i).inv.app (op U) ▷ ((commRingRootsOfUnity p).obj (Scheme.Γ.obj (op U.left))) := by
  change (((tatePresheafRestrictIso a p i).inv.app (op U) ⊗ₘ 𝟙 _) ≫ 𝟙 _) = _
  simp
  rfl

private theorem module_triangle (U : W'.left.Etale) :
    (tatePresheafRestrictIso g p k).inv.app (op U) ≫
      (tatePresheafRestrictIso f p k).inv.app (op ((smallEtaleCompose g).obj U)) ≫
      (etaleTatePresheaf T p k).map (etaleOverCompositionCompObjIso m U).hom.op =
      (tatePresheafRestrictIso h p k).inv.app (op U) := by
  induction k with
  | zero => simp [tatePresheafRestrictIso, etaleTatePresheaf]
  | succ k ih =>
    have hr : (etaleRootsPresheaf T p).map (etaleOverCompositionCompObjIso m U).hom.op =
        𝟙 ((commRingRootsOfUnity p).obj (Scheme.Γ.obj (op U.left))) := by
      change (commRingRootsOfUnity p).map (Scheme.Γ.map (𝟙 U.left).op) = _
      simp
    have hm : (etaleTatePresheaf T p (k+1)).map (etaleOverCompositionCompObjIso m U).hom.op =
        (etaleTatePresheaf T p k).map (etaleOverCompositionCompObjIso m U).hom.op ▷
          ((commRingRootsOfUnity p).obj (Scheme.Γ.obj (op U.left))) := by
      change ((etaleTatePresheaf T p k).map (etaleOverCompositionCompObjIso m U).hom.op ⊗ₘ
        (etaleRootsPresheaf T p).map (etaleOverCompositionCompObjIso m U).hom.op) = _
      rw [hr]
      exact MonoidalCategory.tensorHom_id _ _
    simpa only [restrict_succ_inv, hm, MonoidalCategory.comp_whiskerRight] using!
      congrArg (fun w => w ▷ ((commRingRootsOfUnity p).obj (Scheme.Γ.obj (op U.left)))) ih

private theorem pres_inv_at {X Y : Scheme.{0}} (a : Y ⟶ X) [Etale a] (n i : ℕ) (U : Y.Etale) :
    (presRes a n i).inv.app (op U) =
      (moduleUnderlying n).map ((tatePresheafRestrictIso a n i).inv.app (op U)) := by
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

private theorem pres_triangle (U : W'.left.Etale) :
    (presRes g p k).inv.app (op U) ≫
      (presRes f p k).inv.app (op ((smallEtaleCompose g).obj U)) ≫
      (TP T p k).map (etaleOverCompositionCompObjIso m U).hom.op =
      (presRes h p k).inv.app (op U) := by
  simpa only [pres_inv_at, TP, Functor.comp_map, Functor.map_comp] using!
    congrArg (moduleUnderlying p).map (module_triangle m p k U)

private theorem j_gen_app {X Y : Scheme.{0}} (a : Y ⟶ X) [Etale a] (n i : ℕ) (U : Y.Etale) :
    (toSheafify _ (TP Y n i)).app (op U) ≫ ((J a n i).inv).hom.app (op U) =
    (presRes a n i).inv.app (op U) ≫
      (toSheafify _ (TP X n i)).app (op ((smallEtaleCompose a).obj U)) :=
  NatTrans.congr_app (jinv_on_generators a n i) (op U)

private theorem j_triangle :
    (J g p k).inv ≫ (etaleRestriction.{0,0} g).map (J f p k).inv ≫
      (etaleOverRestrictionCompIso m).hom.app (etaleTateSheaf T p k) = (J h p k).inv := by
  rw [etaleOverRestrictionCompIso_hom_app]
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ ((etaleRestriction.{0,0} h).obj (etaleTateSheaf T p k)).property
  apply NatTrans.ext
  funext U
  let u := U.unop
  let V := (smallEtaleCompose g).obj u
  let i := (etaleOverCompositionCompObjIso m u).hom.op
  change (toSheafify _ (TP W'.left p k)).app (op u) ≫
    (J g p k).inv.hom.app (op u) ≫ (J f p k).inv.hom.app (op V) ≫
      (etaleTateSheaf T p k).obj.map i = (toSheafify _ (TP W'.left p k)).app (op u) ≫ (J h p k).inv.hom.app (op u)
  dsimp only [V]
  erw [reassoc_of% (j_gen_app g p k u), reassoc_of% (j_gen_app f p k ((smallEtaleCompose g).obj u)), j_gen_app h p k u]
  erw [← (toSheafify T.smallEtaleTopology (TP T p k)).naturality i]
  erw [← Category.assoc, ← Category.assoc, Category.assoc _ _ ((TP T p k).map i), pres_triangle m p k u]
  rfl

end

/-- Composition coherence of the given Tate-coefficient pullback isomorphisms,
including a specified composite rather than just a definitional composite. -/
theorem etalePullbackTateSheafIso_comp {X Y Z : Scheme.{0}}
    (a : Z ⟶ Y) (b : Y ⟶ X) (c : Z ⟶ X) (hc : c = a ≫ b)
    [Etale a] [Etale b] [Etale c] (p k : ℕ) :
    (smallEtalePullbackAbComp' a b c hc).hom.app (etaleTateSheaf X p k) ≫
       (etalePullbackTateSheafIso c p k).hom =
    (smallEtalePullbackAb a).map (etalePullbackTateSheafIso b p k).hom ≫
       (etalePullbackTateSheafIso a p k).hom := by
  let m : mk c ⟶ mk b := MorphismProperty.Over.homMk a hc.symm
  let F := etaleTateSheaf X p k
  let D := ((etaleRestriction.{0,0} a).mapIso (J b p k)) ≪≫ J a p k
  let U := (etaleOverRestrictionCompIso m).app F
  have hi : D.inv ≫ U.hom = (J c p k).inv := by
    simpa only [D, Iso.trans_inv, Functor.mapIso_inv, Category.assoc] using! j_triangle m p k
  have hh : U.hom ≫ (J c p k).hom = D.hom := by
    apply (cancel_epi D.inv).mp
    rw [← Category.assoc, hi, Iso.inv_hom_id, Iso.inv_hom_id]
  have hcmp : smallEtalePullbackAbComp' a b c hc = smallEtalePullbackAbCompIso' a b c hc := by
    rw [smallEtalePullbackAbComp'_eq_leftAdjointCompIso, smallEtalePullbackAbCompIso'_def]
    rfl
  have ha := smallEtalePullbackAbCompIso'_hom_app_comp_isoEtaleOverRestriction m F
  change (smallEtalePullbackAbCompIso' a b c hc).hom.app F ≫
    (smallEtalePullbackAbIsoEtaleOverRestriction (mk c)).hom.app F =
    (smallEtalePullbackAb a).map ((smallEtalePullbackAbIsoEtaleOverRestriction (mk b)).hom.app F) ≫
    (smallEtalePullbackAbIsoEtaleOverRestriction (mk a)).hom.app ((etaleRestriction.{0,0} b).obj F) ≫ U.hom at ha
  rw [over_comparison, over_comparison, over_comparison] at ha
  rw [hcmp]
  simp only [decomp, Iso.trans_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  change (smallEtalePullbackAbCompIso' a b c hc).hom.app F ≫ (A c).hom.app F ≫ (J c p k).hom = _
  rw [← Category.assoc, ha]
  simp only [Category.assoc]
  rw [hh]
  change _ ≫ (A a).hom.app _ ≫ (etaleRestriction.{0,0} a).map (J b p k).hom ≫ _ = _
  rw [← NatTrans.naturality_assoc]
  simp only [J, F, Iso.trans_hom, Functor.map_comp, Category.assoc]

/-- Conjugating the canonical coefficient transport for a deck morphism
by the existing Tate pullback isomorphism gives the Tate isomorphism on that morphism. -/
theorem etalePullbackTateSheafIso_deck {X Y : Scheme.{0}}
    (d : Y ⟶ Y) (f : Y ⟶ X) (h : f = d ≫ f) [Etale d] [Etale f] (p k : ℕ) :
    (smallEtalePullbackAb d).map (etalePullbackTateSheafIso f p k).inv ≫
        (smallEtalePullbackAbComp' d f f h).hom.app (etaleTateSheaf X p k) ≫
        (etalePullbackTateSheafIso f p k).hom = (etalePullbackTateSheafIso d p k).hom := by
  rw [etalePullbackTateSheafIso_comp d f f h, ← Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

#print axioms etalePullbackTateSheafIso_comp
#print axioms etalePullbackTateSheafIso_deck
end K124
