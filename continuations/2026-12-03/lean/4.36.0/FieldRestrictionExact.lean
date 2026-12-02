import FieldGeometricRestriction
import Mathlib.Algebra.Homology.HomologySequenceLemmas

noncomputable section
universe u v
open CategoryTheory Limits Opposite AlgebraicGeometry EtaleCohomology
namespace K124
variable {K L : Type u} [Field K] [Field L] [PerfectField L]

private abbrev specMap (f : K →+* L) := Spec.map (CommRingCat.ofHom f)

private theorem sectionMap_natural {X Y : Scheme.{u}} (q : Y ⟶ X)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    {V : X.Etale} {W : Y.Etale} (p : W.left ⟶ V.left) (hp : p ≫ V.hom = W.hom ≫ q) :
    φ.hom.app (op V) ≫ etaleAbelianPullbackLocalSectionMap q G p hp =
      etaleAbelianPullbackLocalSectionMap q F p hp ≫ ((etaleAbelianPullback q).map φ).hom.app (op W) := by
  let P := etaleAbelianPullback q
  let B := (etaleBaseChange q).obj V
  let η := (etaleAbelianPullbackPushforwardAdjunction q).unit
  let i (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) : G.obj.obj (op V) ⟶ (P.obj G).obj.obj (op B) :=
    (η.app G).hom.app (op V)
  let r := etaleBaseChangeLift q p hp
  let ψ := (P.map φ).hom
  have hi : φ.hom.app (op V) ≫ i G = i F ≫ ψ.app (op B) := by
    exact congrArg (fun d : F ⟶ (etaleAbelianPushforward q).obj (P.obj G) => d.hom.app (op V)) (η.naturality φ)
  have hn : ψ.app (op B) ≫ (P.obj G).obj.map r.op = (P.obj F).obj.map r.op ≫ ψ.app (op W) :=
    (ψ.naturality r.op).symm
  change φ.hom.app (op V) ≫ (i G ≫ (P.obj G).obj.map r.op) =
    (i F ≫ (P.obj F).obj.map r.op) ≫ ψ.app (op W)
  rw [← Category.assoc, hi, Category.assoc, hn, ← Category.assoc]

/-- The geometric field-change morphism is natural in every coefficient morphism. -/
theorem fieldSectionColimitBaseChange_naturality (f : K →+* L)
    {F G : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    (finiteGaloisSectionColimitFunctor K).map φ ≫ fieldSectionColimitBaseChange f G =
      fieldSectionColimitBaseChange f F ≫
        (finiteGaloisSectionColimitFunctor L).map ((etaleAbelianPullback (specMap f)).map φ) := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨E,s,rfl⟩ := finiteGaloisSectionColimit_exists_stage K F x
  let D := fieldBaseChangeStage f E
  let P := etaleAbelianPullback (specMap f)
  let ψ := P.map φ
  let ψD := ψ.hom.app (op (finiteGaloisEtaleObject L D))
  let φE := φ.hom.app (op (finiteGaloisEtaleObject K E))
  let iF := finiteGaloisSectionColimitι K F E
  let iG := finiteGaloisSectionColimitι K G E
  let jF := finiteGaloisSectionColimitι L (P.obj F) D
  let jG := finiteGaloisSectionColimitι L (P.obj G) D
  let aF := (fieldSectionBaseChangeDiagram f F).app E
  let aG := (fieldSectionBaseChangeDiagram f G).app E
  let mK := (finiteGaloisSectionColimitFunctor K).map φ
  let mL := (finiteGaloisSectionColimitFunctor L).map ψ
  have hk : mK (iF s) = iG (φE s) := ConcreteCategory.congr_hom (finiteGaloisSectionColimitFunctor_map_ι K φ E) s
  have hl : mL (jF (aF s)) = jG (ψD (aF s)) :=
    ConcreteCategory.congr_hom (finiteGaloisSectionColimitFunctor_map_ι L ψ D) (aF s)
  have hg : fieldSectionColimitBaseChange f G (iG (φE s)) = jG (aG (φE s)) :=
    ConcreteCategory.congr_hom (fieldSectionColimitBaseChange_ι f G E) (φE s)
  have hf : fieldSectionColimitBaseChange f F (iF s) = jF (aF s) :=
    ConcreteCategory.congr_hom (fieldSectionColimitBaseChange_ι f F E) s
  have h : aG (φE s) = ψD (aF s) :=
    ConcreteCategory.congr_hom (sectionMap_natural (specMap f) φ
      (V := finiteGaloisEtaleObject K E) (W := finiteGaloisEtaleObject L D)
      (Spec.map (CommRingCat.ofHom (fieldBaseChangeStageHom f E))) (fieldBaseChangeStage_square f E)) s
  exact (congrArg (fieldSectionColimitBaseChange f G) hk).trans
    (hg.trans ((congrArg jG h).trans (hl.symm.trans (congrArg mL hf.symm))))

private theorem cochainsMap_naturality {R : Type v} [Ring R] [TopologicalSpace R]
    {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (r : H →ₜ* G) {A B : TopRep.{u} R G} {C D : TopRep.{u} R H} (a : A ⟶ B)
    (b : TopRep.res r.toMonoidHom B ⟶ D) (c : TopRep.res r.toMonoidHom A ⟶ C) (d : C ⟶ D)
    (h : ∀ x : A, b.hom (a.hom x) = d.hom (c.hom x)) :
    ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) a ≫
        ContinuousCohomology.cochainsMap r b =
      ContinuousCohomology.cochainsMap r c ≫
        ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id H) d := by
  let l := (TopRep.resFunctor r.toMonoidHom).map a ≫ b
  let m := (TopRep.resFunctor (ContinuousMonoidHom.id H).toMonoidHom).map c ≫ d
  have hm : l = m := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    exact h
  refine (ContinuousCohomology.cochainsMap_comp (ContinuousMonoidHom.id G) r a b).symm.trans ?_
  exact (congrArg (fun e : TopRep.res r.toMonoidHom A ⟶ D =>
    ContinuousCohomology.cochainsMap r e) hm).trans
    (ContinuousCohomology.cochainsMap_comp r (ContinuousMonoidHom.id H) c d)

private def galoisRestriction (f : K →+* L) : Gal(AlgebraicClosure L/L) →ₜ* Gal(AlgebraicClosure K/K) :=
  Field.absoluteGaloisGroup.map f

/-- Actual base change on the entire homogeneous continuous cochain complex,
natural in the coefficient sheaf. -/
def fieldRestrictionCochainTransformation (f : K →+* L) :
    finiteGaloisSectionContinuousCochainsFunctor K ⟶
      etaleAbelianPullback (specMap f) ⋙ finiteGaloisSectionContinuousCochainsFunctor L where
  app F := ContinuousCohomology.cochainsMap (X := finiteGaloisSectionColimitTopRep K F)
    (Y := finiteGaloisSectionColimitTopRep L ((etaleAbelianPullback (specMap f)).obj F))
    (galoisRestriction f) (fieldGeometricCoefficientBaseChange f F)
  naturality {F G} φ := cochainsMap_naturality (galoisRestriction f)
    (finiteGaloisSectionColimitTopRepMap K φ)
    (fieldGeometricCoefficientBaseChange f G) (fieldGeometricCoefficientBaseChange f F)
    (finiteGaloisSectionColimitTopRepMap L ((etaleAbelianPullback (specMap f)).map φ))
    (fun x => ConcreteCategory.congr_hom (fieldSectionColimitBaseChange_naturality f φ) x)

/-- The same change of field on the module-valued complex used by the NYLL
dimension-shift comparison to the original étale cohomology. -/
def fieldRestrictionModuleComplexTransformation (f : K →+* L) :
    finiteGaloisSectionContinuousModuleComplexFunctor K ⟶
      etaleAbelianPullback (specMap f) ⋙ finiteGaloisSectionContinuousModuleComplexFunctor L :=
  Functor.whiskerRight (fieldRestrictionCochainTransformation f)
    ((forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)).mapHomologicalComplex (ComplexShape.up ℕ))

/-- Field base change followed by a specified coefficient map, on the original
Ext-valued étale cohomology. -/
def fieldDerivedRestriction (f : K →+* L)
    {F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}}
    {G : Sheaf (Spec (.of L)).smallEtaleTopology AddCommGrpCat.{u}}
    (φ : (etaleAbelianPullback (specMap f)).obj F ⟶ G) (n : ℕ) :
    Sheaf.H.{u} F n →+ Sheaf.H.{u} G n :=
  (Sheaf.H.map φ n).comp (etaleAbelianCohomologyPullbackMap (specMap f) F n)

/-- The corresponding map between the actual complexes that compute continuous
geometric-section cohomology with the source and target coefficient sheaves. -/
def fieldModuleRestriction (f : K →+* L)
    {F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}}
    {G : Sheaf (Spec (.of L)).smallEtaleTopology AddCommGrpCat.{u}}
    (φ : (etaleAbelianPullback (specMap f)).obj F ⟶ G) :
    (finiteGaloisSectionContinuousModuleComplexFunctor K).obj F ⟶
      (finiteGaloisSectionContinuousModuleComplexFunctor L).obj G :=
  (fieldRestrictionModuleComplexTransformation f).app F ≫
    (finiteGaloisSectionContinuousModuleComplexFunctor L).map φ

omit [PerfectField L] in
/-- Geometric pullback of the original étale Ext classes commutes with the
connecting map of any short exact presentation with a coefficient comparison. -/
theorem fieldDerivedRestriction_delta (f : K →+* L)
    {S : ShortComplex (Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})}
    {T : ShortComplex (Sheaf (Spec (.of L)).smallEtaleTopology AddCommGrpCat.{u})}
    (hS : S.ShortExact) (hT : T.ShortExact)
    (ψ : S.map (etaleAbelianPullback (specMap f)) ⟶ T) (n : ℕ)
    (x : Sheaf.H.{u} S.X₃ n) :
    fieldDerivedRestriction f ψ.τ₁ (n + 1) (Sheaf.H.δ hS n (n+1) rfl x) =
      Sheaf.H.δ hT n (n+1) rfl (fieldDerivedRestriction f ψ.τ₃ n x) := by
  let P := etaleAbelianPullback (specMap f)
  let u := ((etaleAbelianPullbackConstantIso (specMap f)).app (AddCommGrpCat.of (ULift.{u} ℤ))).inv
  have hd : etaleAbelianCohomologyPullbackMap (specMap f) S.X₁ (n+1) (Sheaf.H.δ hS n (n+1) rfl x) =
      Sheaf.H.δ (hS.map_of_exact P) n (n+1) rfl (etaleAbelianCohomologyPullbackMap (specMap f) S.X₃ n x) := by
    change (Abelian.Ext.mk₀ u).comp ((x.comp hS.extClass rfl).mapExactFunctor P) (zero_add (n+1)) =
      ((Abelian.Ext.mk₀ u).comp (x.mapExactFunctor P) (zero_add n)).comp (hS.map_of_exact P).extClass rfl
    rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_extClass]
    exact (Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ u) (x.mapExactFunctor P)
      (hS.map_of_exact P).extClass (zero_add n) rfl (by rw [zero_add])).symm
  exact (congrArg (Sheaf.H.map ψ.τ₁ (n+1)) hd).trans
    (Sheaf.H.δ_naturality n (n+1) rfl (hS.map_of_exact P) hT ψ _).symm

/-- The geometric continuous-cochain restriction commutes with the connecting
map of the same presentation in every degree. -/
theorem fieldModuleRestriction_delta (f : K →+* L)
    {S : ShortComplex (Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})}
    {T : ShortComplex (Sheaf (Spec (.of L)).smallEtaleTopology AddCommGrpCat.{u})}
    (hS : S.ShortExact) (hT : T.ShortExact)
    (ψ : S.map (etaleAbelianPullback (specMap f)) ⟶ T) (n : ℕ) :
    (finiteGaloisSectionContinuousModuleComplex_shortExact K S hS).δ n (n+1) rfl ≫
      HomologicalComplex.homologyMap (fieldModuleRestriction f ψ.τ₁) (n+1) =
        HomologicalComplex.homologyMap (fieldModuleRestriction f ψ.τ₃) n ≫
          (finiteGaloisSectionContinuousModuleComplex_shortExact L T hT).δ n (n+1) rfl := by
  let C := finiteGaloisSectionContinuousModuleComplexFunctor L
  let P := etaleAbelianPullback (specMap f)
  let γ₁ : S.map (finiteGaloisSectionContinuousModuleComplexFunctor K) ⟶ (S.map P).map C :=
    S.mapNatTrans (fieldRestrictionModuleComplexTransformation f)
  let γ₂ : (S.map P).map C ⟶ T.map C := C.mapShortComplex.map ψ
  let γ := γ₁ ≫ γ₂
  exact HomologicalComplex.HomologySequence.δ_naturality γ
    (finiteGaloisSectionContinuousModuleComplex_shortExact K S hS)
    (finiteGaloisSectionContinuousModuleComplex_shortExact L T hT) n (n+1) rfl

end K124
