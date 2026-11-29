import GroundTheory.GlobalFields.ClassFieldConsequences.HilbertClassField
import Development.AutomorphicArithmetic.AutomorphicVarieties.PlacesOfRationals.Minkowski
import Batteries.Tactic.OpenPrivate

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GroundTheory.Global
open private lift_ine from
  Development.AutomorphicArithmetic.AutomorphicVarieties.PlacesOfRationals.Minkowski

noncomputable section

private theorem hilbertClassFieldEqBotOfClassNumberOne
    (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] (hClass : classNumber K = 1) :
    hilbertClassField K Ω = ⊥ := by
  apply IntermediateField.finrank_eq_one_iff.mp
  rw [← IsGalois.card_aut_eq_finrank,
    ← Nat.card_congr (hilbertClassFieldArtinEquiv K Ω).toEquiv,
    Nat.card_eq_fintype_card]
  exact hClass

/-- The fixed field of a continuous character killing all inertia
lies in the Hilbert class field. The kernel need only be closed,
since the criterion is applied to each finite subextension. -/
private theorem hilbertFixingSubgroup_le_ker
    (K Ω T : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsAlgClosed Ω] [CommGroup T]
    [TopologicalSpace T] [T2Space T]
    (χ : G K Ω →* T) (hCont : Continuous χ)
    (hIne : ∀ A : ValuationSubring Ω, ∀ s ∈ Ine (F := K) A, χ s = 1) :
    (hilbertClassField K Ω).fixingSubgroup ≤ χ.ker := by
  letI : IsGalois K Ω := IsAlgClosure.isGalois K Ω
  let H : ClosedSubgroup (G K Ω) :=
    ⟨χ.ker, by change IsClosed {g : G K Ω | χ g = 1}; exact isClosed_eq hCont continuous_const⟩
  letI : H.Normal := by
    change χ.ker.Normal
    infer_instance
  let E := IntermediateField.fixedField H.toSubgroup
  have hFix : E.fixingSubgroup = χ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  letI : IsGalois K E := (InfiniteGalois.normal_iff_isGalois E).mp (by rw [hFix]; infer_instance)
  let eqv : (G K Ω) ⧸ χ.ker ≃* (E ≃ₐ[K] E) := InfiniteGalois.normalAutEquivQuotient H
  let f : (E ≃ₐ[K] E) →* T := (QuotientGroup.kerLift χ).comp eqv.symm.toMonoidHom
  have hf : Function.Injective f := (QuotientGroup.kerLift_injective χ).comp eqv.symm.injective
  letI : IsAbelianGalois K E :=
    { is_comm.comm x y := hf (by simp only [map_mul, mul_comm]) }
  have hEH : E ≤ hilbertClassField K Ω := by
    intro x hx
    let L := IntermediateField.adjoin K {x}
    have hLE : L ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
    letI : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral x)
    letI : NumberField L := NumberField.of_module_finite K L
    letI : IsAbelianGalois K L :=
      IsAbelianGalois.of_algHom (IntermediateField.inclusion hLE)
    letI : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
      IsGaloisGroup.of_isFractionRing _ _ _ K L
    have hUnr : IsUnramifiedEverywhere K L := by
      constructor
      · intro v
        apply (isUnramifiedIn_iff_ramificationIdx K L v).mpr
        intro w hw
        letI : w.asIdeal.LiesOver v.asIdeal := hw
        have hTrivial : w.asIdeal.inertia (L ≃ₐ[K] L) = ⊥ := by
          apply eq_bot_iff.mpr
          intro τ hτ
          obtain ⟨A, g, hRes, hg⟩ := lift_ine L w τ hτ
          have hgE : g ∈ E.fixingSubgroup := by
            rw [hFix]
            exact MonoidHom.mem_ker.mpr (hIne A g hg)
          have hgL : g ∈ L.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hLE hgE
          rw [Subgroup.mem_bot, ← hRes, ← MonoidHom.mem_ker, L.restrictNormalHom_ker]
          exact hgL
        have hCard := Ideal.card_inertia_eq_ramificationIdxIn
          (G := L ≃ₐ[K] L) v.asIdeal w.asIdeal
        rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal (L ≃ₐ[K] L), hTrivial] at hCard
        simpa using hCard.symm
      · intro v w hw
        exact InfinitePlace.isUnramified_iff.mpr (Or.inr (hw ▸ IsTotallyComplex.isComplex v))
    have hLH : L ≤ hilbertClassField K Ω := (le_hilbertClassField_iff K Ω L).mpr hUnr
    exact hLH (IntermediateField.subset_adjoin K {x} (Set.mem_singleton x))
  rw [← hFix]
  exact IntermediateField.fixingSubgroup_antitone hEH

/-- An everywhere unramified continuous character over a totally
complex number field is a character of its ordinary class group. -/
theorem unramifiedCharacterFactorsThroughHilbertArtin
    (K Ω T : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsAlgClosed Ω] [CommGroup T]
    [TopologicalSpace T] [T2Space T]
    (χ : G K Ω →* T) (hCont : Continuous χ)
    (hIne : ∀ A : ValuationSubring Ω, ∀ s ∈ Ine (F := K) A, χ s = 1) :
    ∃ η : ClassGroup (𝓞 K) →* T, ∀ s : G K Ω,
      η ((hilbertClassFieldArtinEquiv K Ω).symm (s.restrictNormal (hilbertClassField K Ω))) =
        χ s := by
  letI : IsGalois K Ω := IsAlgClosure.isGalois K Ω
  let H := hilbertClassField K Ω
  let r : G K Ω →* (H ≃ₐ[K] H) := AlgEquiv.restrictNormalHom H
  have hr : Function.Surjective r :=
    AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := H) (E := Ω)
  have hKer : r.ker ≤ χ.ker := by
    change (AlgEquiv.restrictNormalHom H).ker ≤ χ.ker
    rw [H.restrictNormalHom_ker]
    exact hilbertFixingSubgroup_le_ker K Ω T χ hCont hIne
  let e := QuotientGroup.quotientKerEquivOfSurjective r hr
  let η := (QuotientGroup.lift r.ker χ hKer).comp
    (e.symm.toMonoidHom.comp (hilbertClassFieldArtinEquiv K Ω).toMonoidHom)
  refine ⟨η, fun s => ?_⟩
  change QuotientGroup.lift r.ker χ hKer
    (e.symm ((hilbertClassFieldArtinEquiv K Ω)
      ((hilbertClassFieldArtinEquiv K Ω).symm (r s)))) = _
  rw [MulEquiv.apply_symm_apply, show r s = e (QuotientGroup.mk s) from rfl,
    MulEquiv.symm_apply_apply] <;> rfl

/-- Class number one makes such a continuous unramified character trivial. -/
theorem unramifiedCharacterEqOneOfClassNumberOne
    (K Ω T : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [CommGroup T]
    [TopologicalSpace T] [T2Space T] (hClass : classNumber K = 1)
    (χ : G K Ω →* T) (hCont : Continuous χ)
    (hIne : ∀ A : ValuationSubring Ω, ∀ s ∈ Ine (F := K) A, χ s = 1)
    (s : G K Ω) : χ s = 1 := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  apply MonoidHom.mem_ker.mp
  apply hilbertFixingSubgroup_le_ker K Ω T χ hCont hIne
  rw [hilbertClassFieldEqBotOfClassNumberOne K Ω hClass, IntermediateField.fixingSubgroup_bot]
  exact Subgroup.mem_top s

#print axioms unramifiedCharacterFactorsThroughHilbertArtin
#print axioms unramifiedCharacterEqOneOfClassNumberOne

end

end K124
