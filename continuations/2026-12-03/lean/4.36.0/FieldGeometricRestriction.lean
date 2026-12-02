import FieldStageBaseChange

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale Opposite EtaleCohomology
open Field.absoluteGaloisGroup
namespace K124
variable {K L : Type u} [Field K] [Field L] [PerfectField L]

private def closureRestriction (f : K →+* L) :
    Gal(AlgebraicClosure L/L) →ₜ* Gal(AlgebraicClosure K/K) := Field.absoluteGaloisGroup.map f

private abbrev fspec (f : K →+* L) := Spec.map (CommRingCat.ofHom f)
private abbrev gm (F : Type u) [Field F] := etaleMultiplicativeGroupSheaf (Spec (.of F))

private def discreteCoeffHom {G : Type u} [Group G] [TopologicalSpace G]
    {A B : TopRep.{u} ℤ G} [DiscreteTopology A] (m : A →+ B)
    (hm : ∀ σ a, m (A.ρ σ a) = B.ρ σ (m a)) : A ⟶ B := by
  letI : Module ℤ A := A.hV2
  letI : Module ℤ B := B.hV2
  let l : A →ₗ[ℤ] B :=
    { toFun := m
      map_add' := m.map_add
      map_smul' := fun n x => by simpa only [Int.cast_id, RingHom.id_apply] using map_intCast_smul m ℤ ℤ n x }
  exact TopRep.ofHom
    { toContinuousLinearMap := ⟨l, continuous_of_discreteTopology⟩
      isIntertwining' := fun σ => ContinuousLinearMap.ext (hm σ) }

/-- The continuous coefficient homomorphism induced by geometric inverse image
on the original finite-section colimits, over the actual absolute Galois map. -/
def fieldGeometricCoefficientBaseChange (f : K →+* L)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    TopRep.res (closureRestriction f).toMonoidHom (finiteGaloisSectionColimitTopRep K F) ⟶
      finiteGaloisSectionColimitTopRep L ((etaleAbelianPullback (fspec f)).obj F) := by
  let A := TopRep.res (closureRestriction f).toMonoidHom (finiteGaloisSectionColimitTopRep K F)
  let B := finiteGaloisSectionColimitTopRep L ((etaleAbelianPullback (fspec f)).obj F)
  haveI : DiscreteTopology A := ⟨rfl⟩
  exact discreteCoeffHom (A := A) (B := B) (fieldSectionColimitBaseChange f F).hom
    (fieldSectionColimitBaseChange_equivariant f F)

/-- Continuous cohomology of geometric section coefficients admits the actual
cochain restriction induced by pullback of abelian sheaves under a field embedding. -/
def fieldGeometricCohomologyBaseChange (f : K →+* L)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    continuousCohomology n (finiteGaloisSectionColimitTopRep K F) →+
      continuousCohomology n (finiteGaloisSectionColimitTopRep L ((etaleAbelianPullback (fspec f)).obj F)) :=
  (ContinuousCohomology.map (X := finiteGaloisSectionColimitTopRep K F)
    (Y := finiteGaloisSectionColimitTopRep L ((etaleAbelianPullback (fspec f)).obj F))
    (closureRestriction f) (fieldGeometricCoefficientBaseChange f F) n).hom.toLinearMap.toAddMonoidHom

/-- For Gm we follow geometric inverse image by the actual canonical coefficient
morphism from inverse-image units to units. -/
def fieldGeometricUnitsBaseChange (f : K →+* L) :
    TopRep.res (closureRestriction f).toMonoidHom (finiteGaloisSectionColimitTopRep K (gm K)) ⟶
      finiteGaloisSectionColimitTopRep L (gm L) :=
  fieldGeometricCoefficientBaseChange f (gm K) ≫
    finiteGaloisSectionColimitTopRepMap L (etaleMultiplicativeGroupPullback (fspec f))

/-- The geometric stalk map of Gm agrees with the separable-closure embedding
that NYLL uses in the definition of its arithmetic Brauer restriction. -/
theorem fieldUnitColimitEquiv_baseChange (f : K →+* L) (x : finiteGaloisSectionColimit K (gm K)) :
    fieldUnitColimitEquiv L ((fieldGeometricUnitsBaseChange f).hom x) =
      (Units.map (separableClosureLift f).toMonoidHom).toAdditive (fieldUnitColimitEquiv K x) := by
  obtain ⟨E,s,rfl⟩ := finiteGaloisSectionColimit_exists_stage K (gm K) x
  let D := fieldBaseChangeStage f E
  let G := (etaleAbelianPullback (fspec f)).obj (gm K)
  let i := finiteGaloisSectionColimitι K (gm K) E
  let j := finiteGaloisSectionColimitι L G D
  let k := finiteGaloisSectionColimitι L (gm L) D
  let β := fieldSectionColimitBaseChange f (gm K)
  let α := (fieldSectionBaseChangeDiagram f (gm K)).app E
  let φ := etaleMultiplicativeGroupPullback (fspec f)
  let c := φ.hom.app (op (finiteGaloisEtaleObject L D))
  have hb : β (i s) = j (α s) :=
    ConcreteCategory.congr_hom (fieldSectionColimitBaseChange_ι f (gm K) E) s
  have hc : (finiteGaloisSectionColimitFunctor L).map φ (j (α s)) = k (c (α s)) :=
    ConcreteCategory.congr_hom (finiteGaloisSectionColimitFunctor_map_ι L φ D) (α s)
  have h : (fieldGeometricUnitsBaseChange f).hom (i s) = k (c (α s)) :=
    (congrArg ((finiteGaloisSectionColimitFunctor L).map φ) hb).trans hc
  rw [show (fieldGeometricUnitsBaseChange f).hom (i s) = k (c (α s)) from h]
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  have hL := fieldUnitColimitEquiv_ι_val L D (c (α s))
  have hK := fieldUnitColimitEquiv_ι_val K E s
  have hA := fieldUnitAffineLocalSectionPullback (fspec f)
    (CommRingCat.ofHom (fieldBaseChangeStageHom f E)) (ξ K E) (ξ L D)
    (fieldBaseChangeStage_square f E) s
  exact hL.trans
    ((congrArg (fun t : Additive Dˣ => (t.toMul.val : AlgebraicClosure L)) hA).trans
      (congrArg (closureLift f) hK).symm)

private theorem simultaneous_map_congr {R : Type v} [Ring R] [TopologicalSpace R] {G H : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (X : TopRep.{u} R G) (Y : TopRep.{u} R H) (r s : H →ₜ* G)
    (a : TopRep.res r.toMonoidHom X ⟶ Y) (b : TopRep.res s.toMonoidHom X ⟶ Y)
    (hg : r = s) (hc : ∀ x : X, a.hom x = b.hom x) (n : ℕ) :
    ContinuousCohomology.map r a n = ContinuousCohomology.map s b n := by
  subst s
  have h : a = b := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    exact hc
  rw [h]

/-- Changing groups and coefficients in either order gives the same actual map
on continuous cohomology whenever the group and coefficient squares commute. -/
private theorem continuous_map_square {G H P Q : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (A : TopRep.{u} ℤ G) (B : TopRep.{u} ℤ H) (C : TopRep.{u} ℤ P) (D : TopRep.{u} ℤ Q)
    (p : H →ₜ* G) (q : Q →ₜ* H) (r : P →ₜ* G) (s : Q →ₜ* P)
    (a : TopRep.res p.toMonoidHom A ⟶ B) (b : TopRep.res q.toMonoidHom B ⟶ D)
    (c : TopRep.res r.toMonoidHom A ⟶ C) (d : TopRep.res s.toMonoidHom C ⟶ D)
    (hg : ∀ g, p (q g) = r (s g)) (hc : ∀ x : A, b.hom (a.hom x) = d.hom (c.hom x)) (n : ℕ) :
    ContinuousCohomology.map p a n ≫ ContinuousCohomology.map q b n =
      ContinuousCohomology.map r c n ≫ ContinuousCohomology.map s d n :=
  (ContinuousCohomology.map_comp p q a b n).symm.trans
    ((simultaneous_map_congr A D _ _ _ _ (ContinuousMonoidHom.ext hg) hc n).trans
      (ContinuousCohomology.map_comp r s c d n))

open ClassFieldTheory.Brauer ValuationTheory.Completion

private def continuousMapThroughEquiv {G H : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : H ≃ₜ* G) (X : TopRep.{u} ℤ G) (Y : TopRep.{u} ℤ H)
    (i : TopRep.res e.toMonoidHom X ≅ Y) (n : ℕ) :
    continuousCohomology n X ⟶ continuousCohomology n Y :=
  ContinuousCohomology.map (e : H →ₜ* G) i.hom n



/-- A genuine commuting square of continuous cohomology. On one side the
arrows are induced by pullback on actual étale neighborhoods and on the other by
arithmetic restriction on the units of the separable closure. -/
theorem fieldGeometricUnitCohomologyRestriction_square (f : K →+* L) (n : ℕ) :
    continuousMapThroughEquiv (separableClosureAutContinuousEquiv K) (unitsRep K)
        (finiteGaloisSectionColimitTopRep K (gm K)) (fieldGeometricUnitsIso K) n ≫
      ContinuousCohomology.map (X := finiteGaloisSectionColimitTopRep K (gm K))
        (Y := finiteGaloisSectionColimitTopRep L (gm L)) (closureRestriction f)
        (fieldGeometricUnitsBaseChange f) n =
    ContinuousCohomology.map (X := unitsRep K) (Y := unitsRep L)
        (separableMap f) (galoisUnitsMap (separableMap f) (separableClosureLift f)
          (separableMap_commutes f)) n ≫
      continuousMapThroughEquiv (separableClosureAutContinuousEquiv L) (unitsRep L)
        (finiteGaloisSectionColimitTopRep L (gm L)) (fieldGeometricUnitsIso L) n := by
  unfold continuousMapThroughEquiv
  apply continuous_map_square
  · intro σ
    change _ = (separableClosureAutContinuousEquiv K)
      (Field.absoluteGaloisGroup.map f ((separableClosureAutContinuousEquiv L).symm
        ((separableClosureAutContinuousEquiv L) σ)))
    rw [ContinuousMulEquiv.symm_apply_apply]
    rfl
  · intro x
    apply (fieldUnitColimitEquiv L).injective
    let e := fieldUnitColimitEquiv K
    let m := (Units.map (separableClosureLift f).toMonoidHom).toAdditive
    change fieldUnitColimitEquiv L ((fieldGeometricUnitsBaseChange f).hom (e.symm x)) =
      fieldUnitColimitEquiv L ((fieldUnitColimitEquiv L).symm (m x))
    exact (fieldUnitColimitEquiv_baseChange f (e.symm x)).trans
      ((congrArg m (e.apply_symm_apply x)).trans
        ((fieldUnitColimitEquiv L).apply_symm_apply (m x)).symm)

/-- Arithmetic unit cohomology expressed in geometric-section coordinates. -/
def arithmeticUnitsToGeometricCohomology (M : Type u) [Field M] (n : ℕ) :
    continuousCohomology n (unitsRep M) ≃+
      continuousCohomology n (finiteGaloisSectionColimitTopRep M (gm M)) :=
  AddEquiv.ofBijective
    (continuousMapThroughEquiv (separableClosureAutContinuousEquiv M) (unitsRep M)
      (finiteGaloisSectionColimitTopRep M (gm M)) (fieldGeometricUnitsIso M) n).hom.toLinearMap.toAddMonoidHom
    (ContinuousCohomology.map_bijective_of_groupEquiv (separableClosureAutContinuousEquiv M)
      (X := unitsRep M) (Y := finiteGaloisSectionColimitTopRep M (gm M)) (fieldGeometricUnitsIso M) n)

theorem arithmeticUnitsToGeometricCohomology_fieldEtale (M : Type u) [Field M] (n : ℕ)
    (x : Sheaf.H.{u} (gm M) n) :
    arithmeticUnitsToGeometricCohomology M n (fieldEtaleUnitsCohomologyEquiv M n x) =
      fieldEtaleContinuousCohomologyEquiv M (gm M) n x :=
  (arithmeticUnitsToGeometricCohomology M n).apply_symm_apply _

/-- Restriction on the actual continuous geometric Gm cochains, with the unit
coefficient map supplied by the geometric inverse image of the site. -/
def geometricUnitCohomologyRestriction (f : K →+* L) (n : ℕ) :
    continuousCohomology n (finiteGaloisSectionColimitTopRep K (gm K)) →+
      continuousCohomology n (finiteGaloisSectionColimitTopRep L (gm L)) :=
  (ContinuousCohomology.map (X := finiteGaloisSectionColimitTopRep K (gm K))
    (Y := finiteGaloisSectionColimitTopRep L (gm L)) (closureRestriction f)
    (fieldGeometricUnitsBaseChange f) n).hom.toLinearMap.toAddMonoidHom

/-- The arithmetic restriction in the original Brauer--Hasse--Noether theorem
is literally the map on the actual continuous geometric unit cochains. -/
theorem arithmeticUnitsToGeometricCohomology_restrict (f : K →+* L) (x : Br K) :
    arithmeticUnitsToGeometricCohomology L 2 (restrict f x) =
      geometricUnitCohomologyRestriction f 2 (arithmeticUnitsToGeometricCohomology K 2 x) :=
  (ConcreteCategory.congr_hom (fieldGeometricUnitCohomologyRestriction_square f 2) x).symm

/-- The localization square with the actual étale H² pullback is equivalent to
naturality of the upstream objectwise dimension-shift comparison alone. -/
theorem fieldEtaleUnitsH2BrauerEquiv_pullback_iff (f : K →+* L) (x : Sheaf.H.{u} (gm K) 2) :
    fieldEtaleUnitsH2BrauerEquiv L (etaleMultiplicativeGroupCohomologyPullback (fspec f) 2 x) =
        restrict f (fieldEtaleUnitsH2BrauerEquiv K x) ↔
      fieldEtaleContinuousCohomologyEquiv L (gm L) 2
          (etaleMultiplicativeGroupCohomologyPullback (fspec f) 2 x) =
        geometricUnitCohomologyRestriction f 2 (fieldEtaleContinuousCohomologyEquiv K (gm K) 2 x) := by
  let a := etaleMultiplicativeGroupCohomologyPullback (fspec f) 2 x
  let y := fieldEtaleUnitsH2BrauerEquiv K x
  have hL : arithmeticUnitsToGeometricCohomology L 2 (fieldEtaleUnitsH2BrauerEquiv L a) =
      fieldEtaleContinuousCohomologyEquiv L (gm L) 2 a :=
    arithmeticUnitsToGeometricCohomology_fieldEtale L 2 a
  have hK : arithmeticUnitsToGeometricCohomology K 2 y =
      fieldEtaleContinuousCohomologyEquiv K (gm K) 2 x :=
    arithmeticUnitsToGeometricCohomology_fieldEtale K 2 x
  have h := (arithmeticUnitsToGeometricCohomology_restrict f y).trans
    (congrArg (geometricUnitCohomologyRestriction f 2) hK)
  exact ((arithmeticUnitsToGeometricCohomology L 2).injective.eq_iff).symm.trans
    (congrArg₂ Eq hL h ▸ Iff.rfl)

end K124
