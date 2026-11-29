import GroundTheory.ProfiniteCohomology.RestrictedRamification.IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.SelmerTransport.Places
import HilbertRestrictionLocal
import Mathlib.FieldTheory.Galois.Profinite

namespace K124

open CategoryTheory NumberField IsDedekindDomain Formalism.ConjugateSelfDual
  ReciprocityTheory.Gal GroundTheory.ProfCoh UpperTheory UpperTheory.V.Base

noncomputable section

variable (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  [IsAlgClosure K Ω]

/-- Restriction from the absolute Galois group to the actual
maximal extension unramified outside the chosen set. -/
def restrictAbsoluteToGs (S : Set (HeightOneSpectrum (𝓞 K))) :
    G K Ω →ₜ* galUnramifiedOutside K Ω S := by
  letI : IsGalois K Ω := IsAlgClosure.isGalois K Ω
  exact ⟨AlgEquiv.restrictNormalHom (maxUnramifiedOutside K Ω S),
    InfiniteGalois.restrictNormalHom_continuous _⟩

theorem restrictAbsoluteToGs_surjective (S : Set (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective (restrictAbsoluteToGs K Ω S) := by
  letI : IsGalois K Ω := IsAlgClosure.isGalois K Ω
  exact AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := maxUnramifiedOutside K Ω S) (E := Ω)

/-- Inertia at a place outside the allowed set is killed by this
restriction. The proof works at each finite subfield of the
maximal extension, whether or not that subfield is normal. -/
theorem restrictAbsoluteToGs_eq_one_of_inertia
    (S : Set (HeightOneSpectrum (𝓞 K))) (ℓ : ℕ) [Fact ℓ.Prime]
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S)
    (A : ValuationSubring Ω) (hA : IsPlaceOver A v)
    (σ : G K Ω) (hσ : σ ∈ Ine (F := K) A) : restrictAbsoluteToGs K Ω S σ = 1 := by
  letI : IsGalois K Ω := IsAlgClosure.isGalois K Ω
  by_cases hTop : A = ⊤
  · rw [(places K Ω ℓ A).2.1 hTop |>.1, Subgroup.mem_bot] at hσ
    rw [hσ, map_one]
  let E := maxUnramifiedOutside K Ω S
  change σ.restrictNormal E = 1
  apply AlgEquiv.ext
  intro x
  obtain ⟨F, hF, hFu, hx⟩ := (mem_maxUnramifiedOutside_iff S).1 x.property
  letI : FiniteDimensional K F := hF
  obtain ⟨M, hFM⟩ := exists_finiteGalois_le F
  let L := M.toIntermediateField
  haveI : NumberField L := NumberField.of_module_finite K L
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  letI : IsAlgClosure L Ω :=
    ⟨inferInstance, Algebra.IsAlgebraic.extendScalars (algebraMap K L).injective⟩
  obtain ⟨w, hw⟩ := (places L Ω ℓ A).1 hTop
  have hWV : w.asIdeal.LiesOver v.asIdeal := ⟨by
    ext a
    rw [Ideal.under, Ideal.mem_comap, ← hA, ← hw]
    rfl⟩
  have hσL : σ.restrictNormal L ∈ w.asIdeal.inertia (L ≃ₐ[K] L) := by
    intro a
    change σ.restrictNormal L • a - a ∈ w.asIdeal
    rw [← hw]
    change A.valuation (algebraMap L Ω (((σ.restrictNormal L) (a : L)) - (a : L))) < 1
    rw [map_sub, AlgEquiv.restrictNormal_commutes]
    exact hσ.2 _ ((A.valuation_le_one_iff _).mpr (mem_of_isIntegral_int A a.isIntegral_coe.algebraMap))
  have hFix := ((isUnramifiedIn_iff_inertia hFM v).1 (hFu v hv))
    w.asIdeal w.isPrime hWV (σ.restrictNormal L) hσL x.val hx
  have hFixΩ := congrArg Subtype.val hFix
  change algebraMap L Ω (σ.restrictNormal L ⟨x.val, hFM hx⟩) = x.val at hFixΩ
  rw [AlgEquiv.restrictNormal_commutes] at hFixΩ
  apply Subtype.ext
  change algebraMap E Ω (σ.restrictNormal E x) = x.val
  rw [AlgEquiv.restrictNormal_commutes]
  exact hFixΩ

#print axioms restrictAbsoluteToGs_surjective
#print axioms restrictAbsoluteToGs_eq_one_of_inertia

end

end K124
