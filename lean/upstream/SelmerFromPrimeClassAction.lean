import SelmerFromCyclotomicClassCharacter
import CyclotomicFrobeniusConjugation
import RationalRestrictionContinuous
import Development.AbelianVarietyTheory.Proofs.SatakeParameters.DenseFrobOutside

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GroundTheory.Global UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
  UpperTheory.V.SmallClassNumbers
open scoped Pointwise nonZeroDivisors

noncomputable section

def finitePlaceClass {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

/-- It suffices to verify the class character transformation law on
prime ideal classes under the ordinary cyclotomic field automorphisms. -/
theorem notVanishOfPrimeClassActionAbove83
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (C : IntermediateField ℚ Ω) [NumberField C]
    [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (h83 : 83 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (η : ClassGroup (𝓞 C) →* Multiplicative (ZMod ℓ)) (ηnz : η ≠ 1)
    (hPrime : ∀ (g : Ω ≃ₐ[ℚ] Ω) (v : HeightOneSpectrum (𝓞 C)),
      (η (finitePlaceClass ((g.restrictNormal C) • v))).toAdd =
        residualSelmerCharacter Ω ℓ 62 g * (η (finitePlaceClass v)).toAdd) :
    ¬ Vanish Ω ℓ c 62 := by
  have : IsAlgClosure C Ω :=
    ⟨inferInstance, Algebra.IsAlgebraic.extendScalars (algebraMap ℚ C).injective⟩
  let π := rationalCyclotomicResidue Ω ℓ
  let t := cyclotomicKernelAut Ω ℓ C
  let u := t.symm
  let f : π.ker → ZMod ℓ := fun h => (η (classOfCyclotomicKernel Ω ℓ C h)).toAdd
  have hF : Continuous f := by
    let H := hilbertClassField C Ω
    have h : Continuous fun σ : H ≃ₐ[C] H => (η ((hilbertClassFieldArtinEquiv C Ω).symm σ)).toAdd :=
      continuous_of_discreteTopology
    exact h.comp (continuousCyclotomicRestriction Ω ℓ C)
  have hu : Continuous u := by
    exact (continuousRestrictionOfScalars C).subtype_mk _
  have hAtPrime (σ : Ω ≃ₐ[C] Ω) (v : HeightOneSpectrum (𝓞 C)) (A : ValuationSubring Ω)
      (hv : IsPlaceOver A v) (hσ : IsFrob A (normV v) σ) :
      f (u σ) = (η (finitePlaceClass v)).toAdd := by
    change (η ((hilbertClassFieldArtinEquiv C Ω).symm
      ((t (t.symm σ)).restrictNormal (hilbertClassField C Ω)))).toAdd = _
    rw [t.apply_symm_apply, hilbertRestriction_of_isFrob C Ω ℓ v A hv σ hσ,
      MulEquiv.symm_apply_apply]
    rfl
  refine notVanishOfCyclotomicClassCharacterAbove83 Ω ℓ C h83 c hc η ηnz fun g h => ?_
  let conj := conjugateInKernel π g
  have hConj : Continuous conj :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  let S : Set (Ω ≃ₐ[C] Ω) :=
    {σ | f (conj (u σ)) = residualSelmerCharacter Ω ℓ 62 g * f (u σ)}
  have hClosed : IsClosed S :=
    isClosed_eq (hF.comp (hConj.comp hu)) (continuous_const.mul (hF.comp hu))
  let D : Set (Ω ≃ₐ[C] Ω) :=
    {σ | ∃ v : HeightOneSpectrum (𝓞 C), v ∉ (∅ : Set (HeightOneSpectrum (𝓞 C))) ∧
      ∃ A : ValuationSubring Ω, IsPlaceOver A v ∧ IsFrob A (normV v) σ}
  have hDense : Dense D :=
    GlobalTheory.TraceConjCofinite.dense_frob_outside C Ω ∅ Set.finite_empty
  have hOn : D ⊆ S := by
    rintro σ ⟨v, _, A, hv, hσ⟩
    let σ' := t (conj (u σ))
    have hEq : σ'.restrictScalars ℚ = g * σ.restrictScalars ℚ * g⁻¹ := rfl
    obtain ⟨hA', hσ'⟩ := frobeniusConjugationOverCyclotomicField C g σ σ' hEq v A hv hσ
    have hU' : u σ' = conj (u σ) := t.symm_apply_apply _
    change f (conj (u σ)) = residualSelmerCharacter Ω ℓ 62 g * f (u σ)
    rw [← hU', hAtPrime σ' _ _ hA' hσ', hAtPrime σ v A hv hσ]
    exact hPrime g v
  have hAll := closure_minimal hOn hClosed (hDense.closure_eq ▸ Set.mem_univ (t h))
  change f (conj (u (t h))) = residualSelmerCharacter Ω ℓ 62 g * f (u (t h)) at hAll
  rw [show u (t h) = h from t.symm_apply_apply h] at hAll
  exact hAll

/-- The large-prime specialization of the weight-62 comparison. -/
theorem notVanishOfPrimeClassAction62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (C : IntermediateField ℚ Ω) [NumberField C]
    [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (hLarge : 2 ^ 31 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (η : ClassGroup (𝓞 C) →* Multiplicative (ZMod ℓ)) (ηnz : η ≠ 1)
    (hPrime : ∀ (g : Ω ≃ₐ[ℚ] Ω) (v : HeightOneSpectrum (𝓞 C)),
      (η (finitePlaceClass ((g.restrictNormal C) • v))).toAdd =
        residualSelmerCharacter Ω ℓ 62 g * (η (finitePlaceClass v)).toAdd) :
    ¬ Vanish Ω ℓ c 62 :=
  notVanishOfPrimeClassActionAbove83 Ω ℓ C (by omega) c hc η ηnz hPrime

#print axioms notVanishOfPrimeClassActionAbove83
#print axioms notVanishOfPrimeClassAction62

end

end K124
