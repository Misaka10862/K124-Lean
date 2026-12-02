import FieldRestrictionExact
import Nyll.GaloisCohomology.Topology.ContinuousCohomologyRepresentatives

noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry EtaleCohomology
open ContinuousCohomology TopRep AlgebraicGeometry.FiniteEtale
namespace K124
private abbrev Sh (K : Type u) [Field K] := Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}
private abbrev specMap {K L : Type u} [Field K] [Field L] (f : K →+* L) :=
  Spec.map (CommRingCat.ofHom f)

/-- Forgetting the topology commutes with the homology of every map between the
actual continuous complexes, including maps changing the base field. -/
theorem fieldContinuousModuleHomologyIso_natural {K L : Type u} [Field K] [Field L]
    (F : Sh K) (G : Sh L)
    (t : (finiteGaloisSectionContinuousCochainsFunctor K).obj F ⟶
      (finiteGaloisSectionContinuousCochainsFunctor L).obj G) (n : ℕ)
    (z : ((finiteGaloisSectionContinuousModuleComplexFunctor K).obj F).homology n) :
    ((finiteGaloisSectionContinuousModuleHomologyNatIso L n).app G).hom
        (HomologicalComplex.homologyMap
          (((forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)).mapHomologicalComplex
            (ComplexShape.up ℕ)).map t) n z) =
      HomologicalComplex.homologyMap t n
        (((finiteGaloisSectionContinuousModuleHomologyNatIso K n).app F).hom z) := by
  let U := forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)
  let k := (HomologicalComplex.shortComplexFunctor (TopModuleCat.{u} ℤ) (ComplexShape.up ℕ) n).map t
  exact ConcreteCategory.congr_hom (ShortComplex.mapHomologyIso_hom_naturality k U) z

/-- The degree-zero continuous group/coefficient map is the original
coefficient map on the original invariant values. -/
theorem fieldH0Invariants_restrict {H J : Type u}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (r : J →ₜ* H) (A : TopRep.{u} ℤ H) (B : TopRep.{u} ℤ J)
    (φ : TopRep.res r.toMonoidHom A ⟶ B) (x : continuousCohomology 0 A) :
    ((zeroIso B).hom (ContinuousCohomology.map r φ 0 x)).val = φ.hom (((zeroIso A).hom x).val) := by
  obtain ⟨z,rfl⟩ := π_surjective A 0 x
  have h := ConcreteCategory.congr_hom (π_map r φ 0) z
  change ContinuousCohomology.map r φ 0 (π A 0 z) = π B 0 (cocyclesMap r φ 0 z) at h
  rw [h, zeroIso_hom_π_val, zeroIso_hom_π_val, cochainOfMappedCocycle]
  change φ.hom ((((homogeneousCochains A).iCycles 0) z).val (r 1)) =
    φ.hom ((((homogeneousCochains A).iCycles 0) z).val 1)
  rw [map_one]

/-- At degree zero the original module-homology comparison has exactly the
underlying geometric stalk value of the descended global section. -/
theorem fieldModuleH0_global_germ (K : Type u) [Field K] (F : Sh K)
    (x : ((finiteGaloisSectionContinuousModuleComplexFunctor K).obj F).homology 0) :
    finiteGaloisBaseToColimit K F (((finiteGaloisSectionContinuousModuleH0BaseNatIso K).app F).hom x) =
      ((zeroIso (finiteGaloisSectionColimitTopRep K F)).hom
        (((finiteGaloisSectionContinuousModuleHomologyNatIso K 0).app F).hom x)).val := by
  let h := ((zeroIso (finiteGaloisSectionColimitTopRep K F)).hom
    (((finiteGaloisSectionContinuousModuleHomologyNatIso K 0).app F).hom x))
  exact congrArg Subtype.val ((finiteGaloisBaseInvariantsAddEquiv K F).apply_symm_apply h)

/-- Global sections followed through the actual geometric stalk pullback have the
same germ as the original derived-degree-zero pullback with its coefficient map. -/
theorem fieldH0_geometricGerm_naturality {K L : Type u} [Field K] [Field L] [PerfectField L]
    (f : K →+* L) (F : Sh K) (G : Sh L)
    (φ : (etaleAbelianPullback (specMap f)).obj F ⟶ G) (x : Sheaf.H.{u} F 0) :
    finiteGaloisBaseToColimit L G (fieldEtaleH0SectionsEquiv L G (fieldDerivedRestriction f φ 0 x)) =
      (finiteGaloisSectionColimitFunctor L).map φ
        (fieldSectionColimitBaseChange f F (finiteGaloisBaseToColimit K F (fieldEtaleH0SectionsEquiv K F x))) := by
  let q := specMap f
  let P := etaleAbelianPullback q
  let E : FiniteGaloisIntermediateField K (AlgebraicClosure K) := ⊥
  let D := fieldBaseChangeStage f E
  let V := finiteGaloisEtaleObject K E
  let W := finiteGaloisEtaleObject L D
  let l := Spec.map (CommRingCat.ofHom (fieldBaseChangeStageHom f E))
  let hl := fieldBaseChangeStage_square f E
  let τ (Z : Scheme.{u}) := MorphismProperty.Over.mkIdTerminal
    (show MorphismProperty Scheme.{u} from @Etale) Z
  let bK := finiteEtaleCoverBaseMap (Spec (.of K)) (FiniteEtale.mk (ξ K E))
  let bL := finiteEtaleCoverBaseMap (Spec (.of L)) (FiniteEtale.mk (ξ L D))
  let xK := fieldEtaleH0SectionsEquiv K F x
  let y := fieldDerivedRestriction f φ 0 x
  let xL := fieldEtaleH0SectionsEquiv L G y
  let a := (fieldSectionBaseChangeDiagram f F).app E
  let c := φ.hom.app (op W)
  let t := F.obj.map bK.op xK
  have hsec := etaleAbelianCohomologyPullbackCoeff_zero_local_sections q F G φ (V := V) (W := W) l hl x
  have hK : (τ (Spec (.of K))).from V = bK := (τ _).hom_ext _ _
  have hL : (τ (Spec (.of L))).from W = bL := (τ _).hom_ext _ _
  have hTK : τ (Spec (.of K)) = fieldEtaleIdentityIsTerminal K := Subsingleton.elim _ _
  have hTL : τ (Spec (.of L)) = fieldEtaleIdentityIsTerminal L := Subsingleton.elim _ _
  dsimp only at hsec
  rw [hK,hL] at hsec
  dsimp only [τ] at hTK hTL
  erw [hTK,hTL] at hsec
  have hcoeff := ConcreteCategory.congr_hom (etaleAbelianPullbackLocalSectionMap_coeff q F G φ
      (V := V) (W := W) l hl) t
  have hs : G.obj.map bL.op xL = c (a t) := hsec.trans hcoeff.symm
  let iK := finiteGaloisSectionColimitι K F E
  let j := finiteGaloisSectionColimitι L (P.obj F) D
  let iL := finiteGaloisSectionColimitι L G D
  let β := fieldSectionColimitBaseChange f F
  let m := (finiteGaloisSectionColimitFunctor L).map φ
  have gK : finiteGaloisBaseToColimit K F xK = iK t :=
    ConcreteCategory.congr_hom (finiteGaloisBaseToColimit_eq_stage K F E) xK
  have gL : finiteGaloisBaseToColimit L G xL = iL (G.obj.map bL.op xL) :=
    ConcreteCategory.congr_hom (finiteGaloisBaseToColimit_eq_stage L G D) xL
  have hι : β (iK t) = j (a t) := ConcreteCategory.congr_hom (fieldSectionColimitBaseChange_ι f F E) t
  have hφ : m (j (a t)) = iL (c (a t)) :=
    ConcreteCategory.congr_hom (finiteGaloisSectionColimitFunctor_map_ι L φ D) (a t)
  exact gL.trans ((congrArg iL hs).trans (hφ.symm.trans
    (congrArg m (hι.symm.trans (congrArg β gK).symm))))

end K124
