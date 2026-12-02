import FiniteResidueRootsH2

open CategoryTheory AlgebraicGeometry EtaleCohomology Stacks.Kummer NumberField IsDedekindDomain
noncomputable section
namespace K124.Native436

/-- Restriction of roots-of-unity cohomology to the actual residue field. -/
def rootsH2ToResidue (A : Type) [CommRing A] [IsLocalRing A] (p : ℕ) :
    Sheaf.H.{0} (etaleRootsOfUnitySheaf (Spec (.of A)) p) 2 →+
      Sheaf.H.{0} (etaleRootsOfUnitySheaf (Spec (.of (IsLocalRing.ResidueField A))) p) 2 :=
  etaleRootsOfUnityCohomologyPullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) p 2

theorem rootsH2_zero_of_residue_injection (A : Type) [CommRing A] [IsLocalRing A]
    [Finite (IsLocalRing.ResidueField A)] (p : ℕ) (hp : 0 < p) (hu : IsUnit (p : A))
    (hi : Function.Injective (rootsH2ToResidue A p)) :
    Subsingleton (Sheaf.H.{0} (etaleRootsOfUnitySheaf (Spec (.of A)) p) 2) := by
  have hr : IsUnit (p : IsLocalRing.ResidueField A) := by
    simpa only [map_natCast] using hu.map (IsLocalRing.residue A)
  have z := finiteField_etaleRootsH2 (IsLocalRing.ResidueField A) p hp hr
  exact ⟨fun a b => hi (z.elim _ _)⟩

/-- The remaining local comparison concerns only the residue maps of the actual
valuation rings at finite places away from p. -/
theorem cover_generic_zero_of_residue_injections (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hinj : ∀ v : HeightOneSpectrum (𝓞 (CyclotomicField p ℚ)), (p : 𝓞 (CyclotomicField p ℚ)) ∉ v.asIdeal →
      Function.Injective (rootsH2ToResidue (v.adicCompletionIntegers (CyclotomicField p ℚ)) p))
    (x : (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2) (hx : p • x = 0) :
    etaleBrauerPullback (canonicalNumberFieldPoint p) x = 0 := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hz := IsCyclotomicExtension.zeta_spec p ℚ K
  refine cover_generic_zero_of_integer_pullbacks p hp x ?_
  change ∀ (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∉ v.asIdeal),
    etaleBrauerPullback (valuationIntegersPointOnRootCover p hz v hv) x = 0
  intro v hv
  let A := v.adicCompletionIntegers K
  let : Finite (IsLocalRing.ResidueField A) := GlobalTheory.SelfDualGenus.finite_residueField_adicCompletionIntegers v
  have hu : IsUnit (p : A) := by
    simpa only [map_natCast] using (GlobalTheory.SelfDualGenus.isUnit_algebraMap_iff v (p : 𝓞 K)).mpr hv
  let f := etaleBrauerPullback (valuationIntegersPointOnRootCover p hz v hv)
  have ht : p • f x = 0 := (map_nsmul f p x).symm.trans ((congrArg f hx).trans (map_zero f))
  exact n_torsion_zero_of_rootsH2 p (Fact.out : p.Prime).pos hu
    (rootsH2_zero_of_residue_injection A p (Fact.out : p.Prime).pos hu (hinj v hv)) _ ht

#print axioms rootsH2ToResidue
#print axioms rootsH2_zero_of_residue_injection
#print axioms cover_generic_zero_of_residue_injections
end K124.Native436
