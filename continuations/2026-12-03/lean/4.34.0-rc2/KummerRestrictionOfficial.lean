import CyclotomicKummerGeometricDeck
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedGeometricStalkSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleSectionsPullbackRestriction

open CategoryTheory AlgebraicGeometry Opposite Stacks.EtaleCohomology
open scoped MonoidalCategory TensorProduct
noncomputable section
namespace K124
open private tatePresheafRestrictIso resSite from CyclotomicPullbackConstantTate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def projectRootInclusion (X : Scheme.{0}) (n : ℕ) :
    etaleAbelianRootsSheaf X n ⟶ Stacks.Kummer.multiplicativeSheaf.{0,0} X := by
  refine ⟨{ app := ?_, naturality := ?_ }⟩
  · intro U
    exact AddCommGrpCat.uliftFunctor.{1,0}.map
      (AddCommGrpCat.ofHom ((rootsOfUnity (n+1) (Γ(U.unop.left, ⊤) : Type)).subtype.toAdditive))
  · intro U V f
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private theorem projectRootInclusion_stacks (X : Scheme.{0}) (n : ℕ) :
    (kummerRootsIsoEtaleAbelianRoots X n).hom ≫ projectRootInclusion X n =
      Stacks.Kummer.rootsOfUnityι.{0,0} X (n+1) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  rfl

variable {X Y : Scheme.{0}} (d : Y ⟶ X) [Etale d]
private abbrev L := etaleRestriction.{0,0} d

private def rootRes (n : ℕ) :
    (L d).obj (etaleAbelianRootsSheaf X n) ≅ etaleAbelianRootsSheaf Y n :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))

private def gmRes :
    (L d).obj (Stacks.Kummer.multiplicativeSheaf.{0,0} X) ≅ Stacks.Kummer.multiplicativeSheaf.{0,0} Y :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))

private def muRes (n : ℕ) :
    (L d).obj (Stacks.Kummer.rootsOfUnitySheaf.{0,0} X (n+1)) ≅ Stacks.Kummer.rootsOfUnitySheaf.{0,0} Y (n+1) :=
  (L d).mapIso (kummerRootsIsoEtaleAbelianRoots X n) ≪≫ rootRes d n ≪≫ (kummerRootsIsoEtaleAbelianRoots Y n).symm

private theorem muRes_iota (n : ℕ) :
    (muRes d n).hom ≫ Stacks.Kummer.rootsOfUnityι.{0,0} Y (n+1) =
      (L d).map (Stacks.Kummer.rootsOfUnityι.{0,0} X (n+1)) ≫ (gmRes d).hom := by
  rw [← projectRootInclusion_stacks Y n, ← projectRootInclusion_stacks X n]
  have hs : (rootRes d n).hom ≫ projectRootInclusion Y n =
      (L d).map (projectRootInclusion X n) ≫ (gmRes d).hom := by
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
  simp only [muRes, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, hs, Functor.map_comp]

/-- The identity-on-sections morphism along restriction transposes to restriction
of units along the projection of the scheme-theoretic fibre product. -/
private theorem gmRes_transpose :
    (etaleRestrictionAbelianDirectImageAdj.{0,0} d).homEquiv _ _ (gmRes d).hom =
      multiplicativeDirectImageComparison.{0,0} d := by
  rw [Adjunction.homEquiv_unit]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  induction V using Opposite.rec with | op V => ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rw [etaleRestrictionAbelianDirectImageAdj_unit_app_hom_app]
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem transposeUniq {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} {R : D ⥤ C} (A : F ⊣ R) (B : G ⊣ R) {P : C} {Q : D} (m : G.obj P ⟶ Q) :
    A.homEquiv P Q ((A.leftAdjointUniq B).hom.app P ≫ m) = B.homEquiv P Q m := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, R.map_comp, ← Category.assoc,
    Adjunction.unit_leftAdjointUniq_hom_app A B P]

private abbrev restrictIso :=
  (smallEtaleAdjunctionAb d).leftAdjointUniq (etaleRestrictionAbelianDirectImageAdj.{0,0} d)

private theorem gmRes_official :
    (restrictIso d).hom.app (Stacks.Kummer.multiplicativeSheaf.{0,0} X) ≫ (gmRes d).hom =
      (smallEtalePullbackAbIsoEtaleAbelianInverseImage d).hom.app _ ≫
        Stacks.Kummer.multiplicativeInverseImageComparison.{0,0} d := by
  apply ((smallEtaleAdjunctionAb d).homEquiv _ _).injective
  exact (transposeUniq (smallEtaleAdjunctionAb d) (etaleRestrictionAbelianDirectImageAdj.{0,0} d) _).trans
    ((gmRes_transpose d).trans ((Stacks.Kummer.multiplicativeInverseImageComparison_transpose.{0,0} d).symm.trans
      (transposeUniq (smallEtaleAdjunctionAb d) (etaleAbelianInverseImageDirectImageAdj.{0,0} d) _).symm))

private theorem rootsCompare {C D : Type*} [Category C] [Category D]
    {F L P : C ⥤ D} (b : F ≅ L) (c : F ≅ P) {M U : C} {M' U' : D}
    (i : M ⟶ U) (j : M' ⟶ U') [Mono j] (l : L.obj M ⟶ M') (q : P.obj M ⟶ M')
    (h : L.obj U ⟶ U') (k : P.obj U ⟶ U')
    (hl : l ≫ j = L.map i ≫ h) (hq : q ≫ j = P.map i ≫ k)
    (hu : b.hom.app U ≫ h = c.hom.app U ≫ k) :
    b.hom.app M ≫ l = c.hom.app M ≫ q := by
  rw [← cancel_mono j, Category.assoc, Category.assoc, hl, hq,
    ← Category.assoc, ← b.hom.naturality i, Category.assoc, hu,
    ← Category.assoc, c.hom.naturality i, Category.assoc]

private theorem muRes_official (n : ℕ) :
    (restrictIso d).hom.app (Stacks.Kummer.rootsOfUnitySheaf.{0,0} X (n+1)) ≫ (muRes d n).hom =
      (smallEtalePullbackAbIsoEtaleAbelianInverseImage d).hom.app _ ≫
        Stacks.Kummer.rootsOfUnityInverseImageComparison.{0,0} d (n+1) :=
  rootsCompare (restrictIso d) (smallEtalePullbackAbIsoEtaleAbelianInverseImage d)
    (Stacks.Kummer.rootsOfUnityι.{0,0} X (n+1)) (Stacks.Kummer.rootsOfUnityι.{0,0} Y (n+1))
    _ _ _ _ (muRes_iota d n) (Stacks.Kummer.rootsOfUnityInverseImageComparison_comp_rootsOfUnityι.{0,0} d (n+1))
    (gmRes_official d)

open private S preRestr absTatePre absRestr from CyclotomicDeckSheafScalars
open private modLift from CyclotomicCoverTensorPowers

private abbrev rSheafify :=
  (Scheme.Etale.smallEtaleCompose d).pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{1}
    Y.smallEtaleTopology X.smallEtaleTopology

private theorem restrict_seed {P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{1}} {Q : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{1}}
    {A : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}} {B : Sheaf Y.smallEtaleTopology AddCommGrpCat.{1}}
    (p : (S X).obj P ⟶ A) (q : (S Y).obj Q ⟶ B) (rP : (preRestr d).obj P ⟶ Q) (rA : (L d).obj A ⟶ B)
    (h : (preRestr d).map (toSheafify X.smallEtaleTopology P ≫ p.hom) ≫ rA.hom =
      rP ≫ toSheafify Y.smallEtaleTopology Q ≫ q.hom) :
    (rSheafify d).hom.app P ≫ (L d).map p ≫ rA = (S Y).map rP ≫ q := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext Y.smallEtaleTopology _ _ B.property
  change toSheafify _ _ ≫ ((rSheafify d).hom.app P).hom ≫ (preRestr d).map p.hom ≫ rA.hom =
    toSheafify _ _ ≫ sheafifyMap _ rP ≫ q.hom
  have ht : toSheafify Y.smallEtaleTopology ((preRestr d).obj P) ≫ ((rSheafify d).hom.app P).hom =
      (preRestr d).map (toSheafify X.smallEtaleTopology P) :=
    (Scheme.Etale.smallEtaleCompose d).toSheafify_pullbackSheafificationCompatibility AddCommGrpCat.{1}
      Y.smallEtaleTopology X.smallEtaleTopology P
  erw [← Category.assoc, ht,
    ← Category.assoc, ← (preRestr d).map_comp, h, ← Category.assoc _ (sheafifyMap _ rP),
    ← toSheafify_naturality, Category.assoc]

private theorem toFirstSeed (X : Scheme.{0}) (n : ℕ) :
    toSheafify X.smallEtaleTopology (absTatePre X (n+1) 1) ≫ (etaleFirstTateIsoRoots X n).hom.hom =
      Functor.whiskerRight (λ_ (etaleRootsPresheaf X (n+1))).hom (modLift (n+1)) := by
  let Q := etaleAbelianRootsSheaf X n
  let u := Functor.whiskerRight (λ_ (etaleRootsPresheaf X (n+1))).hom (modLift (n+1))
  have h : toSheafify X.smallEtaleTopology Q.obj ≫ (sheafificationIso Q).inv.hom = 𝟙 _ :=
    (sheafToPresheaf _ _).congr_map (sheafificationIso Q).hom_inv_id
  change _ ≫ sheafifyMap _ u ≫ (sheafificationIso Q).inv.hom = u
  have hu : u ≫ toSheafify X.smallEtaleTopology Q.obj =
      toSheafify X.smallEtaleTopology (absTatePre X (n+1) 1) ≫ sheafifyMap X.smallEtaleTopology u :=
    toSheafify_naturality _ u
  erw [← Category.assoc, ← hu, Category.assoc, h, Category.comp_id]

private lemma ext_on_tensors {R M N : Type} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {T : Type 1} [AddCommMonoid T] (f g : ULift.{1} (M ⊗[R] N) →+ T)
    (ht : ∀ a b, f (ULift.up (a ⊗ₜ[R] b)) = g (ULift.up (a ⊗ₜ[R] b))) : f = g := by
  ext z
  obtain ⟨z⟩ := z
  induction z using TensorProduct.induction_on with
  | zero => exact f.map_zero.trans g.map_zero.symm
  | tmul a b => exact ht a b
  | add a b ha hb =>
    change f (ULift.up a + ULift.up b) = g (ULift.up a + ULift.up b)
    rw [map_add, map_add, ha, hb]

private theorem restrict_first_tate (n : ℕ) :
    (rSheafify d).hom.app (absTatePre X (n+1) 1) ≫
        (L d).map (etaleFirstTateIsoRoots X n).hom ≫ (rootRes d n).hom =
      (S Y).map (absRestr d (n+1) 1).hom ≫ (etaleFirstTateIsoRoots Y n).hom := by
  apply restrict_seed
  rw [toFirstSeed, toFirstSeed]
  apply NatTrans.ext
  funext V
  apply AddCommGrpCat.hom_ext
  apply ext_on_tensors (R := ZMod (n+1)) (M := ZMod (n+1))
    (N := (etaleRootsPresheaf Y (n+1)).obj V)
  intro a b
  rfl

private theorem firstTate_geometry (n : ℕ) :
    (etalePullbackTateSheafIso d (n+1) 1).hom ≫ (etaleFirstTateIsoRoots Y n).hom =
      (smallEtalePullbackAb d).map (etaleFirstTateIsoRoots X n).hom ≫
        (restrictIso d).hom.app (etaleAbelianRootsSheaf X n) ≫ (rootRes d n).hom := by
  let P := absTatePre X (n+1) 1
  let e := (rSheafify d).app P
  let t := (S Y).map (absRestr d (n+1) 1).hom
  let hX := (etaleFirstTateIsoRoots X n).hom
  let hY := (etaleFirstTateIsoRoots Y n).hom
  let b := (rootRes d n).hom
  let a := (restrictIso d).hom
  have hr : e.inv ≫ t ≫ hY = (L d).map hX ≫ b := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact (restrict_first_tate d n).symm
  change (a.app _ ≫ e.inv ≫ t) ≫ hY = (smallEtalePullbackAb d).map hX ≫ a.app _ ≫ b
  rw [Category.assoc, Category.assoc, hr, ← Category.assoc (a.app _), ← a.naturality, Category.assoc]

private theorem identifyRootTransport {C D : Type*} [Category C] [Category D]
    {F L : C ⥤ D} (a : F ≅ L) {T R M : C} {T' R' M' : D}
    (x : T ≅ R) (y : T' ≅ R') (i : M ≅ R) (j : M' ≅ R') (h : F.obj T ⟶ T') (r : L.obj R ⟶ R')
    (hs : h ≫ y.hom = F.map x.hom ≫ a.hom.app R ≫ r) :
    F.map (x ≪≫ i.symm).inv ≫ h ≫ (y ≪≫ j.symm).hom = a.hom.app M ≫ L.map i.hom ≫ r ≫ j.inv := by
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, F.map_comp, Category.assoc]
  rw [← Category.assoc h y.hom, hs, Category.assoc, Category.assoc,
    ← Category.assoc (F.map x.inv) (F.map x.hom), ← F.map_comp, x.inv_hom_id, F.map_id,
    Category.id_comp, ← Category.assoc (F.map i.hom) (a.hom.app R), a.hom.naturality, Category.assoc]

/-- The geometric pullback used for the deck eigenvalue is the Stacks Kummer
inverse-image morphism after the official comparison of inverse-image functors. -/
theorem geometricKummerPullback_eq_official (n : ℕ) :
    geometricKummerPullback d n =
      (smallEtalePullbackAbIsoEtaleAbelianInverseImage d).hom.app _ ≫
        Stacks.Kummer.rootsOfUnityInverseImageComparison.{0,0} d (n+1) := by
  refine Eq.trans ?_ (muRes_official d n)
  exact identifyRootTransport (restrictIso d) (etaleFirstTateIsoRoots X n) (etaleFirstTateIsoRoots Y n)
    (kummerRootsIsoEtaleAbelianRoots X n) (kummerRootsIsoEtaleAbelianRoots Y n)
    (etalePullbackTateSheafIso d (n+1) 1).hom (rootRes d n).hom (firstTate_geometry d n)

theorem cyclotomicKummerDeckMap_eq_official (ℓ : ℕ) [Fact ℓ.Prime] (u : (ZMod ℓ)ˣ) :
    let d := (primeCyclotomicDeck ℓ u).hom
    cyclotomicKummerDeckMap ℓ u = (smallEtalePullbackAbIsoEtaleAbelianInverseImage d).hom.app _ ≫
      Stacks.Kummer.rootsOfUnityInverseImageComparison.{0,0} d ℓ := by
  cases ℓ with
  | zero => exact False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl)
  | succ n => exact (cyclotomicKummerDeckMap_eq_geometric n u).trans (geometricKummerPullback_eq_official _ n)

#print axioms geometricKummerPullback_eq_official
#print axioms cyclotomicKummerDeckMap_eq_official
#print axioms restrict_first_tate
#print axioms muRes_official
#print axioms muRes_iota
#print axioms gmRes_transpose
end K124
end
