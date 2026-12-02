import FieldComparisonInvariants
import FieldComparisonFirstDegree

noncomputable section
universe u v
open CategoryTheory Limits Opposite AlgebraicGeometry EtaleCohomology
open TopRep ContinuousCohomology ClassFieldTheory.Brauer
namespace K124

private abbrev Sh (K : Type u) [Field K] := Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}
private abbrev specMap {K L : Type u} [Field K] [Field L] (f : K →+* L) :=
  Spec.map (CommRingCat.ofHom f)
private def gr {K L : Type u} [Field K] [Field L] (f : K →+* L) :
    Gal(AlgebraicClosure L/L) →ₜ* Gal(AlgebraicClosure K/K) := Field.absoluteGaloisGroup.map f

private theorem cochain_comp_coeff {R : Type v} [Ring R] [TopologicalSpace R]
    {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (r : H →ₜ* G) {X : TopRep.{u} R G} {Y Z : TopRep.{u} R H} (a : TopRep.res r.toMonoidHom X ⟶ Y) (b : Y ⟶ Z) :
    cochainsMap r (a ≫ b) = cochainsMap r a ≫ cochainsMap (ContinuousMonoidHom.id H) b :=
  cochainsMap_comp r (ContinuousMonoidHom.id H) a b

variable {K L : Type u} [Field K] [Field L] [PerfectField L]

/-- Geometric restriction followed by the specified morphism of topological
geometric coefficients. -/
def fieldCoefficientRestriction (f : K →+* L) {F : Sh K} {G : Sh L}
    (φ : (etaleAbelianPullback (specMap f)).obj F ⟶ G) :
    TopRep.res (gr f).toMonoidHom (finiteGaloisSectionColimitTopRep K F) ⟶ finiteGaloisSectionColimitTopRep L G :=
  fieldGeometricCoefficientBaseChange f F ≫ finiteGaloisSectionColimitTopRepMap L φ

def fieldCohomologyRestriction (f : K →+* L) {F : Sh K} {G : Sh L}
    (φ : (etaleAbelianPullback (specMap f)).obj F ⟶ G) (n : ℕ) :
    continuousCohomology n (finiteGaloisSectionColimitTopRep K F) →+
      continuousCohomology n (finiteGaloisSectionColimitTopRep L G) :=
  (ContinuousCohomology.map (X := finiteGaloisSectionColimitTopRep K F)
    (Y := finiteGaloisSectionColimitTopRep L G) (gr f) (fieldCoefficientRestriction f φ) n).hom.toLinearMap.toAddMonoidHom

/-- The comparison that forgets topology commutes with the actual base-change
cochain map and its coefficient morphism in every degree. -/
theorem fieldRestriction_forgetTopology_natural (f : K →+* L) {F : Sh K} {G : Sh L}
    (φ : (etaleAbelianPullback (specMap f)).obj F ⟶ G) (n : ℕ)
    (z : ((finiteGaloisSectionContinuousModuleComplexFunctor K).obj F).homology n) :
    ((finiteGaloisSectionContinuousModuleHomologyNatIso L n).app G).hom
      (HomologicalComplex.homologyMap (fieldModuleRestriction f φ) n z) =
    fieldCohomologyRestriction f φ n (((finiteGaloisSectionContinuousModuleHomologyNatIso K n).app F).hom z) := by
  let U := (forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)).mapHomologicalComplex (ComplexShape.up ℕ)
  let a := fieldGeometricCoefficientBaseChange f F
  let b := finiteGaloisSectionColimitTopRepMap L φ
  let t := cochainsMap (X := finiteGaloisSectionColimitTopRep K F) (Y := finiteGaloisSectionColimitTopRep L G)
    (gr f) (fieldCoefficientRestriction f φ)
  let tA := (fieldRestrictionCochainTransformation f).app F
  let tB := (finiteGaloisSectionContinuousCochainsFunctor L).map φ
  have ht : t = tA ≫ tB := cochain_comp_coeff (gr f) a b
  have hM : U.map t = fieldModuleRestriction f φ := (congrArg U.map ht).trans (U.map_comp tA tB)
  exact (congrArg (fun m : (finiteGaloisSectionContinuousModuleComplexFunctor K).obj F ⟶
      (finiteGaloisSectionContinuousModuleComplexFunctor L).obj G =>
    ((finiteGaloisSectionContinuousModuleHomologyNatIso L n).app G).hom
    (HomologicalComplex.homologyMap m n z)) hM.symm).trans (fieldContinuousModuleHomologyIso_natural F G t n z)

private def detect (M : Type u) [Field M] (F : Sh M)
    (x : ((finiteGaloisSectionContinuousModuleComplexFunctor M).obj F).homology 0) :
    finiteGaloisSectionColimit M F :=
  ((zeroIso (finiteGaloisSectionColimitTopRep M F)).hom
    (((finiteGaloisSectionContinuousModuleHomologyNatIso M 0).app F).hom x)).val

private theorem detect_injective (M : Type u) [Field M] (F : Sh M) : Function.Injective (detect M F) := by
  intro x y h
  apply ((finiteGaloisSectionContinuousModuleHomologyNatIso M 0).app F).addCommGroupIsoToAddEquiv.injective
  apply (ConcreteCategory.bijective_of_isIso (zeroIso (finiteGaloisSectionColimitTopRep M F)).hom).injective
  exact Subtype.ext h

private theorem detect_fieldEtale (M : Type u) [Field M] (F : Sh M) (x : Sheaf.H.{u} F 0) :
    detect M F (fieldEtaleContinuousModuleEquiv M 0 F x) =
      finiteGaloisBaseToColimit M F (fieldEtaleH0SectionsEquiv M F x) := by
  let h := (finiteGaloisSectionContinuousModuleH0BaseNatIso M).app F
  exact (fieldModuleH0_global_germ M F _).symm.trans
    (congrArg (finiteGaloisBaseToColimit M F) (Iso.inv_hom_id_apply h (fieldEtaleH0SectionsEquiv M F x)))

/-- Degree-zero naturality of the actual field comparison for every abelian
étale coefficient and all geometric field embeddings with perfect target. -/
theorem fieldComparisonNaturalAt_zero (f : K →+* L) : FieldComparisonNaturalAt f 0 := by
  intro F G φ x
  apply detect_injective L G
  let z := fieldEtaleContinuousModuleEquiv K 0 F x
  let a := fieldCoefficientRestriction f φ
  let s := ((finiteGaloisSectionContinuousModuleHomologyNatIso K 0).app F).hom z
  let Z (y : continuousCohomology 0 (finiteGaloisSectionColimitTopRep L G)) :=
    ((zeroIso (finiteGaloisSectionColimitTopRep L G)).hom y).val
  have h0 := fieldH0Invariants_restrict (gr f) (finiteGaloisSectionColimitTopRep K F)
    (finiteGaloisSectionColimitTopRep L G) a s
  have hR : detect L G (HomologicalComplex.homologyMap (fieldModuleRestriction f φ) 0 z) =
      a.hom (detect K F z) :=
    (congrArg Z (fieldRestriction_forgetTopology_natural f φ 0 z)).trans h0
  exact (detect_fieldEtale L G (fieldDerivedRestriction f φ 0 x)).trans
    ((fieldH0_geometricGerm_naturality f F G φ x).trans
      ((congrArg a.hom (detect_fieldEtale K F x)).symm.trans hR.symm))

/-- The published NYLL field comparison is natural in every degree across a
field embedding, relative to every morphism of the pulled-back coefficient sheaf. -/
theorem fieldEtaleContinuousCohomologyEquiv_naturality (f : K →+* L)
    {F : Sh K} {G : Sh L} (φ : (etaleAbelianPullback (specMap f)).obj F ⟶ G)
    (n : ℕ) (x : Sheaf.H.{u} F n) :
    fieldEtaleContinuousCohomologyEquiv L G n (fieldDerivedRestriction f φ n x) =
      fieldCohomologyRestriction f φ n (fieldEtaleContinuousCohomologyEquiv K F n x) := by
  have h := fieldComparisonNaturalAt_of_zero f (fieldComparisonNaturalAt_zero f) n F G φ x
  exact (congrArg ((finiteGaloisSectionContinuousModuleHomologyNatIso L n).app G).hom h).trans
    (fieldRestriction_forgetTopology_natural f φ n _)

/-- Pullback of the original étale unit-sheaf H² commutes with the Brauer restriction
used by Brauer--Hasse--Noether. -/
theorem fieldEtaleUnitsH2BrauerEquiv_pullback (f : K →+* L)
    (x : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf (Spec (.of K))) 2) :
    fieldEtaleUnitsH2BrauerEquiv L (etaleMultiplicativeGroupCohomologyPullback (specMap f) 2 x) =
      restrict f (fieldEtaleUnitsH2BrauerEquiv K x) :=
  (fieldEtaleUnitsH2BrauerEquiv_pullback_iff f x).mpr
    (fieldEtaleContinuousCohomologyEquiv_naturality f (etaleMultiplicativeGroupPullback (specMap f)) 2 x)

open NumberField IsDedekindDomain

/-- In an odd prime cyclotomic number field, vanishing of the actual geometric
étale pullbacks to all finite completions away from the conductor detects H²(Gm). -/
theorem cyclotomicFieldEtaleUnitsH2_eq_zero_of_completion_pullbacks
    (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    [IsCyclotomicExtension {p} ℚ K]
    (x : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf (Spec (.of K))) 2)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∉ v.asIdeal →
      etaleMultiplicativeGroupCohomologyPullback (Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K)))) 2 x = 0) :
    x = 0 := by
  apply cyclotomicFieldEtaleUnitsH2_eq_zero_of_brauer_invariants_off_conductor K p hp x
  intro v hv
  have h := fieldEtaleUnitsH2BrauerEquiv_pullback (algebraMap K (v.adicCompletion K)) x
  rw [hoff v hv, map_zero] at h
  rw [localization_apply]
  change placeBrauerInvariant K (.inl v) (restrict (algebraMap K (v.adicCompletion K))
    (fieldEtaleUnitsH2BrauerEquiv K x)) = 0
  rw [← h, map_zero]

end K124
