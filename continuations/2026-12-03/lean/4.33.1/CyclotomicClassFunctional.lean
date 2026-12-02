import HilbertRestrictionLocal
import CyclotomicClassGroupAction
import RationalCyclotomicResidue
import CyclotomicWeightSpaceCore
import RationalRestrictionContinuous
import Development.AbelianVarietyTheory.Proofs.SatakeParameters.DenseFrobOutside
import Batteries.Tactic.OpenPrivate

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GroundTheory.Global
open scoped Pointwise nonZeroDivisors
open private classGroupMultiples from ClassGroupModPrimeCore

noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000

/-- A character valued in the additive residue field factors through
the actual mod-prime ideal-class quotient. -/
theorem existsClassFunctionalOfCharacter {ℓ : ℕ} [Fact ℓ.Prime]
    (K : Type) [Field K] [NumberField K] (η : ClassGroup (𝓞 K) →* Multiplicative (ZMod ℓ)) :
    ∃ f : ClassGroupModPrime ℓ K →ₗ[ZMod ℓ] ZMod ℓ, ∀ a : ClassGroup (𝓞 K),
      f (classGroupResidue ℓ K (Additive.ofMul a)) = (η a).toAdd := by
  let a : Additive (ClassGroup (𝓞 K)) →+ ZMod ℓ :=
    { toFun := fun x => (η x.toMul).toAdd
      map_zero' := by change (η 1).toAdd = 0; rw [map_one] <;> rfl
      map_add' := fun x y => by
        change (η (x.toMul * y.toMul)).toAdd = (η x.toMul).toAdd + (η y.toMul).toAdd
        rw [map_mul] <;> rfl }
  have hKer : classGroupMultiples ℓ K ≤ a.ker := by
    rintro _ ⟨b, rfl⟩
    change a (ℓ • b) = 0
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]
  letI : (classGroupMultiples ℓ K).Normal := ⟨fun n hn g => by
    rw [add_comm g n, add_assoc, add_neg_cancel, add_zero]
    exact hn⟩
  let f : ClassGroupModPrime ℓ K →+ ZMod ℓ :=
    QuotientAddGroup.lift (classGroupMultiples ℓ K) a hKer
  exact ⟨f.toZModLinearMap ℓ, fun _ => rfl⟩

/-- The equivariance of a class functional is determined by its
values on the actual prime-ideal classes. -/
theorem classFunctionalEquivariantOfPrimeClasses62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (C : IntermediateField ℚ Ω) [NumberField C]
    [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (f : ClassGroupModPrime ℓ C →ₗ[ZMod ℓ] ZMod ℓ) (g : Ω ≃ₐ[ℚ] Ω)
    (hPrime : ∀ w : HeightOneSpectrum (𝓞 C),
      f (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass ((g.restrictNormal C) • w)))) =
        residualTwistOnUnits ℓ 62 (rationalCyclotomicResidue Ω ℓ g) *
          f (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass w)))) :
    ∀ v : ClassGroupModPrime ℓ C,
      f (cyclotomicClassGroupAction Ω ℓ C (rationalCyclotomicResidue Ω ℓ g) v) =
        residualTwistOnUnits ℓ 62 (rationalCyclotomicResidue Ω ℓ g) * f v := by
  haveI : IsAlgClosure C Ω :=
    ⟨inferInstance, Algebra.IsAlgebraic.extendScalars (algebraMap ℚ C).injective⟩
  haveI : IsGalois C Ω := IsAlgClosure.isGalois C Ω
  letI : Normal C Ω := (IsAlgClosure.isGalois C Ω).to_normal
  let H := hilbertClassField C Ω
  let A := hilbertClassFieldArtinEquiv C Ω
  let r : G C Ω →* (H ≃ₐ[C] H) := AlgEquiv.restrictNormalHom H
  let q (σ : G C Ω) := classGroupResidue ℓ C (Additive.ofMul (A.symm (r σ)))
  let ρ := cyclotomicClassGroupAction Ω ℓ C (rationalCyclotomicResidue Ω ℓ g)
  let c := residualTwistOnUnits ℓ 62 (rationalCyclotomicResidue Ω ℓ g)
  have hq (w : HeightOneSpectrum (𝓞 C)) (B : ValuationSubring Ω) (hB : IsPlaceOver B w)
      (σ : G C Ω) (hσ : IsFrob B (normV w) σ) :
      q σ = classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass w)) := by
    change classGroupResidue ℓ C (Additive.ofMul (A.symm (σ.restrictNormal H))) = _
    rw [hilbertRestriction_of_isFrob C Ω ℓ w B hB σ hσ, A.symm_apply_apply]
    rfl
  let Z : Set (G C Ω) := {σ | f (ρ (q σ)) = c * f (q σ)}
  have hr : Continuous r := InfiniteGalois.restrictNormalHom_continuous H
  have hLeft : Continuous fun σ : G C Ω => f (ρ (q σ)) :=
    (continuous_of_discreteTopology : Continuous fun τ : H ≃ₐ[C] H =>
      f (ρ (classGroupResidue ℓ C (Additive.ofMul (A.symm τ))))).comp hr
  have hRight : Continuous fun σ : G C Ω => c * f (q σ) :=
    (continuous_of_discreteTopology : Continuous fun τ : H ≃ₐ[C] H =>
      c * f (classGroupResidue ℓ C (Additive.ofMul (A.symm τ)))).comp hr
  have hClosed : IsClosed Z := isClosed_eq hLeft hRight
  let D : Set (G C Ω) :=
    {σ | ∃ v : HeightOneSpectrum (𝓞 C), v ∉ (∅ : Set (HeightOneSpectrum (𝓞 C))) ∧
      ∃ B : ValuationSubring Ω, IsPlaceOver B v ∧ IsFrob B (normV v) σ}
  have hDense : Dense D :=
    GlobalTheory.TraceConjCofinite.dense_frob_outside C Ω ∅ Set.finite_empty
  have hOn : D ⊆ Z := by
    rintro σ ⟨w, _, B, hB, hσ⟩
    change f (ρ (q σ)) = c * f (q σ)
    rw [hq w B hB σ hσ]
    change f (cyclotomicClassGroupAction Ω ℓ C (rationalCyclotomicResidue Ω ℓ g)
      (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass w)))) = _
    rw [← cyclotomicClassGroupAction_on_prime_class Ω ℓ C g w]
    exact hPrime w
  intro v
  obtain ⟨a, rfl⟩ := classGroupResidue_surjective ℓ C v
  have hrSurj : Function.Surjective r :=
    AlgEquiv.restrictNormalHom_surjective (F := C) (K₁ := H) (E := Ω)
  obtain ⟨σ, hσ⟩ := hrSurj (A a.toMul)
  have hVal : q σ = classGroupResidue ℓ C a := by
    change classGroupResidue ℓ C (Additive.ofMul (A.symm (r σ))) = _
    rw [hσ, A.symm_apply_apply] <;> rfl
  have hAll : σ ∈ Z := closure_minimal hOn hClosed (hDense.closure_eq ▸ Set.mem_univ σ)
  change f (ρ (q σ)) = c * f (q σ) at hAll
  rw [hVal] at hAll
  exact hAll

#print axioms existsClassFunctionalOfCharacter
#print axioms classFunctionalEquivariantOfPrimeClasses62

end

end K124
