import CyclotomicKernelAutCore
import ClassDualWeightProjection
import CyclotomicClassFunctional
import CyclotomicFrobeniusConjugation
import UnramifiedCharactersClassNumberOne
import ResidualLocalCoboundary
import Mathlib.Topology.Instances.ZMod

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GroundTheory.Global
open scoped Pointwise

noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

/-- If the weight -62 class component vanishes, every residual
cocycle killing inertia on the cyclotomic kernel is a coboundary.
This is the reverse implication from the cyclotomic-class detection. -/
theorem residualCocycleCoboundaryOfKernelInertia62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hOdd : 2 < ℓ)
    (C : IntermediateField ℚ Ω) [NumberField C]
    [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (hWeight : ∀ v : cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω ℓ C), v = 0)
    (z : G ℚ Ω → ZMod ℓ) (hzCont : Continuous z)
    (hz : ∀ g h, z (g * h) = z g +
      residualTwistOnUnits ℓ 62 (rationalCyclotomicResidue Ω ℓ g) * z h)
    (hI : ∀ A : ValuationSubring Ω, ∀ s : (rationalCyclotomicResidue Ω ℓ).ker,
      s.val ∈ Ine (F := ℚ) A → z s.val = 0) :
    ∃ m : ZMod ℓ, ∀ g : G ℚ Ω,
      z g = residualTwistOnUnits ℓ 62 (rationalCyclotomicResidue Ω ℓ g) * m - m := by
  letI : IsCMField C :=
    IsCyclotomicExtension.Rat.isCMField C (S := {ℓ}) ⟨ℓ, by simp, hOdd⟩
  letI : IsAlgClosure C Ω :=
    ⟨inferInstance, Algebra.IsAlgebraic.extendScalars (algebraMap ℚ C).injective⟩
  let π := rationalCyclotomicResidue Ω ℓ
  let χ := residualTwistOnUnits ℓ 62
  let t := cyclotomicKernelAut Ω ℓ C
  let r : G C Ω →* G ℚ Ω := AlgEquiv.restrictScalarsHom ℚ
  have hr (s : G C Ω) : π (r s) = 1 :=
    MonoidHom.mem_ker.mp (t.symm s).property
  have hzOne : z 1 = 0 := by
    have he := hz 1 1
    simp only [one_mul, map_one] at he
    linear_combination -he
  have hConj (g u : G ℚ Ω) (hu : π u = 1) : z (g * u * g⁻¹) = χ (π g) * z u := by
    have hInv : z g + χ (π g) * z g⁻¹ = 0 := by
      rw [← hz, mul_inv_cancel, hzOne]
    calc
      z (g * u * g⁻¹) = (z g + χ (π g) * z u) + χ (π g) * z g⁻¹ := by
        rw [hz, hz g u, map_mul π, hu, mul_one]
      _ = _ := by rw [add_right_comm, hInv, zero_add]
  let φ : G C Ω →* Multiplicative (ZMod ℓ) :=
    { toFun := fun s => Multiplicative.ofAdd (z (r s))
      map_one' := by rw [map_one r, hzOne] <;> rfl
      map_mul' := fun s s' => by
        rw [map_mul r, hz, hr s, map_one χ, one_mul]
        rfl }
  have hφCont : Continuous φ := by
    change Continuous (z ∘ r)
    exact hzCont.comp (continuousRestrictionOfScalars C)
  have hφIne (A : ValuationSubring Ω) (s : G C Ω) (hs : s ∈ Ine (F := C) A) : φ s = 1 := by
    have hsQ : (t.symm s).val ∈ Ine (F := ℚ) A := ⟨hs.1, hs.2⟩
    change z (r s) = 0
    exact hI A (t.symm s) hsQ
  obtain ⟨η, hη⟩ := unramifiedCharacterFactorsThroughHilbertArtin C Ω
    (Multiplicative (ZMod ℓ)) φ hφCont hφIne
  obtain ⟨f, hf⟩ := existsClassFunctionalOfCharacter C η
  have hFrob (w : HeightOneSpectrum (𝓞 C)) (A : ValuationSubring Ω) (hA : IsPlaceOver A w)
      (σ : G C Ω) (hs : IsFrob A (normV w) σ) :
      f (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass w))) = z (r σ) := by
    rw [hf]
    have he := hη σ
    rw [hilbertRestriction_of_isFrob C Ω ℓ w A hA σ hs, MulEquiv.symm_apply_apply] at he
    exact congrArg Multiplicative.toAdd he
  have hPrime (g : G ℚ Ω) (w : HeightOneSpectrum (𝓞 C)) :
      f (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass ((g.restrictNormal C) • w)))) =
        χ (π g) * f (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass w))) := by
    obtain ⟨A, hA⟩ := exists_isPlaceOver Ω w
    obtain ⟨σ, hσ⟩ := exists_isFrob hA
    let σ' := t (conjugateInKernel π g (t.symm σ))
    have hRes : r σ' = g * r σ * g⁻¹ := rfl
    obtain ⟨hA', hσ'⟩ := frobeniusConjugationOverCyclotomicField C g σ σ' hRes w A hA hσ
    rw [hFrob _ _ hA' σ' hσ', hFrob _ _ hA σ hσ, hRes, hConj g (r σ) (hr σ)]
  let ψ : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ :=
    { toFun := fun a => a ^ (-(62 : ℤ))
      map_one' := one_zpow _
      map_mul' := fun a b => by rw [mul_zpow] }
  have hCard : (Fintype.card (ZMod ℓ)ˣ : ZMod ℓ) ≠ 0 := by
    rw [ZMod.card_units]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr fun hd =>
      (not_le_of_gt (by omega : ℓ - 1 < ℓ)) (Nat.le_of_dvd (by omega) hd)
  have hZero : f = 0 := by
    apply equivariantFunctionalEqZeroOfZeroWeightSpace (cyclotomicClassGroupAction Ω ℓ C) ψ hCard
    · intro v hv
      exact congrArg Subtype.val (hWeight ⟨v, hv⟩)
    · intro a v
      obtain ⟨g, hg⟩ := rationalCyclotomicResidue_surjective Ω ℓ a
      have h := classFunctionalEquivariantOfPrimeClasses62 Ω ℓ C f g (hPrime g) v
      rw [hg] at h
      exact h
  have hKer (g : G ℚ Ω) (hg : π g = 1) : z g = 0 := by
    let s := t ⟨g, MonoidHom.mem_ker.mpr hg⟩
    have hS : r s = g := rfl
    let a := (hilbertClassFieldArtinEquiv C Ω).symm (s.restrictNormal (hilbertClassField C Ω))
    have he : f (classGroupResidue ℓ C (Additive.ofMul a)) = z (r s) :=
      (hf a).trans (congrArg Multiplicative.toAdd (hη s))
    rw [hZero, LinearMap.zero_apply, hS] at he
    exact he.symm
  obtain ⟨m, hm⟩ := residualLocalCoboundaryOfProjection π χ ⊤ z hz (fun g _ hg => hKer g hg)
  exact ⟨m, fun g => hm g (Subgroup.mem_top g)⟩

/-- The same conclusion for a cocycle unramified away from the
coefficient prime and locally a coboundary at that prime. -/
theorem residualCocycleCoboundaryOfCyclotomicClassVanishing62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hOdd : 2 < ℓ)
    (C : IntermediateField ℚ Ω) [NumberField C]
    [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (hWeight : ∀ v : cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω ℓ C), v = 0)
    (z : G ℚ Ω → ZMod ℓ) (hzCont : Continuous z)
    (hz : ∀ g h, z (g * h) = z g + residualSelmerCharacter Ω ℓ 62 g * z h)
    (hAway : ∀ A : ValuationSubring Ω, ¬ A.valuation (ℓ : Ω) < 1 →
      ∀ g ∈ Ine (F := ℚ) A, z g = 0)
    (hAt : ∀ A : ValuationSubring Ω, A.valuation (ℓ : Ω) < 1 →
      ∃ m : ZMod ℓ, ∀ g ∈ Dec (F := ℚ) A, z g = residualSelmerCharacter Ω ℓ 62 g * m - m) :
    ∃ m : ZMod ℓ, ∀ g : G ℚ Ω, z g = residualSelmerCharacter Ω ℓ 62 g * m - m := by
  simp only [residualSelmerCharacter_eq_residueTwist] at hz hAt ⊢
  refine residualCocycleCoboundaryOfKernelInertia62 Ω ℓ hOdd C hWeight z hzCont hz fun A g hg => ?_
  by_cases hℓ : A.valuation (ℓ : Ω) < 1
  · obtain ⟨m, hm⟩ := hAt A hℓ
    rw [hm g.val (Ine_le_Dec A hg), MonoidHom.mem_ker.mp g.property, map_one,
      one_mul, sub_self]
  · exact hAway A hℓ g.val hg

#print axioms residualCocycleCoboundaryOfKernelInertia62
#print axioms residualCocycleCoboundaryOfCyclotomicClassVanishing62

end

end K124
