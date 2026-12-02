import FieldUnitColimit
import BrauerOnePlace
import Nyll.GaloisCohomology.Topology.ContinuousRestrictionEquiv

noncomputable section
set_option maxHeartbeats 300000
universe u
open CategoryTheory AlgebraicGeometry ValuationTheory.Completion EtaleCohomology
open ClassFieldTheory.Brauer NumberField

namespace K124
variable (K : Type u) [Field K]

private def discreteIntCoeffIso {G : Type u} [Group G] [TopologicalSpace G]
    {A B : TopRep.{u} ℤ G} [DiscreteTopology A] [DiscreteTopology B] (e : A ≃+ B)
    (he : ∀ σ a, e (A.ρ σ a) = B.ρ σ (e a)) : A ≅ B := by
  letI : Module ℤ A := A.hV2
  letI : Module ℤ B := B.hV2
  let l : A →ₗ[ℤ] B :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun n x => by simpa only [Int.cast_id, RingHom.id_apply] using map_intCast_smul e ℤ ℤ n x }
  let f : A ⟶ B := TopRep.ofHom
    { toContinuousLinearMap := ⟨l, continuous_of_discreteTopology⟩
      isIntertwining' := fun σ => ContinuousLinearMap.ext (he σ) }
  exact ContinuousCohomology.discreteCoefficientIsoOfBijective f e.bijective

private def continuousEquivOfGroupEquiv {G H : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : H ≃ₜ* G) (X : TopRep.{u} ℤ G) (Y : TopRep.{u} ℤ H)
    (i : TopRep.res e.toMonoidHom X ≅ Y) (n : ℕ) :
    continuousCohomology n X ≃+ continuousCohomology n Y :=
  AddEquiv.ofBijective (ContinuousCohomology.map (e : H →ₜ* G) i.hom n).hom.toLinearMap.toAddMonoidHom
    (ContinuousCohomology.map_bijective_of_groupEquiv e i n)

private abbrev geometricUnits := finiteGaloisSectionColimitTopRep K
  (etaleMultiplicativeGroupSheaf (Spec (.of K)))

/-- The canonical identification of the two actual topological unit coefficients. -/
def fieldGeometricUnitsIso :
    TopRep.res (separableClosureAutContinuousEquiv K).toMonoidHom (unitsRep K) ≅
      geometricUnits K := by
  let X := TopRep.res (separableClosureAutContinuousEquiv K).toMonoidHom (unitsRep K)
  let Y := geometricUnits K
  let e : X ≃+ Y := (fieldUnitColimitEquiv K).symm
  haveI : DiscreteTopology X := show DiscreteTopology (unitsRep K) by infer_instance
  haveI : DiscreteTopology Y := ⟨rfl⟩
  apply discreteIntCoeffIso (A := X) (B := Y) e
  intro σ a
  apply (fieldUnitColimitEquiv K).injective
  change fieldUnitColimitEquiv K (e ((unitsRep K).ρ ((separableClosureAutContinuousEquiv K) σ) a)) =
    fieldUnitColimitEquiv K ((geometricUnits K).ρ σ (e a))
  exact ((fieldUnitColimitEquiv K).apply_symm_apply _).trans
    ((congrArg ((unitsRep K).ρ ((separableClosureAutContinuousEquiv K) σ))
      ((fieldUnitColimitEquiv K).apply_symm_apply a)).symm.trans
      (fieldUnitColimitEquiv_action K σ (e a)).symm)

/-- Over every field, the actual étale unit cohomology identifies, in every degree,
with continuous Galois cohomology of the units of its separable closure. -/
def fieldEtaleUnitsCohomologyEquiv (n : ℕ) :
    Sheaf.H.{u} (etaleMultiplicativeGroupSheaf (Spec (.of K))) n ≃+
      continuousCohomology n (unitsRep K) := by
  exact (fieldEtaleContinuousCohomologyEquiv K _ n).trans
    (continuousEquivOfGroupEquiv (separableClosureAutContinuousEquiv K)
      (unitsRep K) (geometricUnits K) (fieldGeometricUnitsIso K) n).symm

/-- Degree two identifies the actual étale unit-sheaf classes with the global
Brauer classes used by the NYLL local invariant map. -/
def fieldEtaleUnitsH2BrauerEquiv :
    Sheaf.H.{u} (etaleMultiplicativeGroupSheaf (Spec (.of K))) 2 ≃+ Br K :=
  fieldEtaleUnitsCohomologyEquiv K 2

/-- Vanishing after the actual global Brauer localization away from the conductor
detects degree-two étale unit classes in every odd prime cyclotomic number field. -/
theorem cyclotomicFieldEtaleUnitsH2_eq_zero_of_brauer_invariants_off_conductor
    [NumberField K] (p : ℕ) [Fact p.Prime] (hp : 2 < p) [IsCyclotomicExtension {p} ℚ K]
    (x : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf (Spec (.of K))) 2)
    (hoff : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∉ v.asIdeal →
      placeBrauerInvariant K (.inl v) (localization K (fieldEtaleUnitsH2BrauerEquiv K x) (.inl v)) = 0) :
    x = 0 := by
  apply (fieldEtaleUnitsH2BrauerEquiv K).injective
  rw [map_zero]
  exact cyclotomicBrauer_eq_zero_of_invariants_off_conductor K p hp _ hoff

end K124
