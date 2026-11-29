import CyclotomicKernelFixedField
import HilbertRestrictionLocal
import ResidualSelmerFromCyclotomicKernel

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000

namespace K124

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GroundTheory.Global
  UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.SmallClassNumbers

noncomputable section

variable (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
  (ℓ : ℕ) [Fact ℓ.Prime] (C : IntermediateField ℚ Ω)
  [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C]

local notation "Kern" => MonoidHom.ker (rationalCyclotomicResidue Ω ℓ)
local notation "H" => hilbertClassField C Ω

def cyclotomicKernelAut : Kern ≃* (Ω ≃ₐ[C] Ω) :=
  (MulEquiv.subgroupCongr (rationalCyclotomicKernel_eq_fixingSubgroup Ω ℓ C)).trans
    C.fixingSubgroupEquiv

/-- Restriction followed by inverse Artin reciprocity. -/
def classOfCyclotomicKernel : Kern →* ClassGroup (𝓞 C) :=
  (hilbertClassFieldArtinEquiv C Ω).symm.toMonoidHom.comp
    ((AlgEquiv.restrictNormalHom H).comp (cyclotomicKernelAut Ω ℓ C).toMonoidHom)

private theorem cyclotomicRestrictionSurjective :
    Function.Surjective (classOfCyclotomicKernel Ω ℓ C) := by
  have : IsAlgClosure C Ω :=
    ⟨inferInstance, Algebra.IsAlgebraic.extendScalars (algebraMap ℚ C).injective⟩
  intro a
  let artin := hilbertClassFieldArtinEquiv C Ω
  let t := cyclotomicKernelAut Ω ℓ C
  have hSurj : Function.Surjective (AlgEquiv.restrictNormalHom (F := C) (K₁ := Ω) H) :=
    AlgEquiv.restrictNormalHom_surjective (F := C) (K₁ := H) (E := Ω)
  obtain ⟨σ, hσ⟩ := hSurj (artin a)
  refine ⟨t.symm σ, ?_⟩
  change artin.symm (AlgEquiv.restrictNormalHom H (t (t.symm σ))) = a
  rw [t.apply_symm_apply, hσ, artin.symm_apply_apply]

theorem continuousCyclotomicRestriction :
    Continuous ((AlgEquiv.restrictNormalHom H).comp (cyclotomicKernelAut Ω ℓ C).toMonoidHom) := by
  let r : Kern →* (H ≃ₐ[C] H) :=
    (AlgEquiv.restrictNormalHom H).comp (cyclotomicKernelAut Ω ℓ C).toMonoidHom
  let E := IntermediateField.restrictScalars ℚ H
  have : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ C H
  have hKer : (r.ker : Set Kern) = Subtype.val ⁻¹' (E.fixingSubgroup : Set (Ω ≃ₐ[ℚ] Ω)) := by
    ext h
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, SetLike.mem_coe,
      IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hh x hx
      have ha := AlgEquiv.restrictNormal_commutes (cyclotomicKernelAut Ω ℓ C h) H ⟨x, hx⟩
      change ((r h ⟨x, hx⟩ : H) : Ω) = h.val x at ha
      rwa [hh, AlgEquiv.one_apply, eq_comm] at ha
    · intro hh
      ext x
      have ha := AlgEquiv.restrictNormal_commutes (cyclotomicKernelAut Ω ℓ C h) H x
      change ((r h x : H) : Ω) = h.val (x : Ω) at ha
      rwa [hh x x.property] at ha
  have hOpen : IsOpen (r.ker : Set Kern) := by
    rw [hKer]
    exact (IntermediateField.fixingSubgroup_isOpen E).preimage continuous_subtype_val
  change Continuous r
  apply continuous_of_continuousAt_one r
  apply continuousAt_def.mpr
  intro U hU
  have hOne : (1 : H ≃ₐ[C] H) ∈ U := by
    apply mem_of_mem_nhds
    simpa only [map_one] using hU
  refine Filter.mem_of_superset (hOpen.mem_nhds r.ker.one_mem) fun h hh => ?_
  change r h ∈ U
  rwa [MonoidHom.mem_ker.mp hh]

/-- An equivariant nonzero character of the cyclotomic ideal class group
gives a nonzero strict Selmer class in weight 62. Its equivariance is
expressed via inverse Artin reciprocity on the absolute cyclotomic kernel. -/
theorem notVanishOfCyclotomicClassCharacterAbove83
    (h83 : 83 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (η : ClassGroup (𝓞 C) →* Multiplicative (ZMod ℓ))
    (ηnz : η ≠ 1)
    (hEquiv : ∀ (g : Ω ≃ₐ[ℚ] Ω) (h : Kern),
      (η (classOfCyclotomicKernel Ω ℓ C (conjugateInKernel (rationalCyclotomicResidue Ω ℓ) g h))).toAdd =
        residualSelmerCharacter Ω ℓ 62 g * (η (classOfCyclotomicKernel Ω ℓ C h)).toAdd) :
    ¬ Vanish Ω ℓ c 62 := by
  have : IsAlgClosure C Ω :=
    ⟨inferInstance, Algebra.IsAlgebraic.extendScalars (algebraMap ℚ C).injective⟩
  let f := η.comp (classOfCyclotomicKernel Ω ℓ C)
  have hCont : Continuous fun h : Kern => (f h).toAdd := by
    have hη : Continuous fun g : H ≃ₐ[C] H => (η ((hilbertClassFieldArtinEquiv C Ω).symm g)).toAdd :=
      continuous_of_discreteTopology
    exact hη.comp (continuousCyclotomicRestriction Ω ℓ C)
  obtain ⟨a, ha⟩ : ∃ a, η a ≠ 1 := by
    by_contra h
    apply ηnz
    ext a
    by_contra ha
    exact h ⟨a, ha⟩
  obtain ⟨h₀, hh₀⟩ := cyclotomicRestrictionSurjective Ω ℓ C a
  have hnz : (f h₀).toAdd ≠ 0 := by
    change η (classOfCyclotomicKernel Ω ℓ C h₀) ≠ 1
    rwa [hh₀]
  have hZero (h : Kern) (hh : (cyclotomicKernelAut Ω ℓ C h).restrictNormal H = 1) : (f h).toAdd = 0 := by
    change η ((hilbertClassFieldArtinEquiv C Ω).symm ((cyclotomicKernelAut Ω ℓ C h).restrictNormal H)) = 1
    rw [hh, map_one, map_one]
  refine notVanishOfCyclotomicKernelCharacterAbove83 Ω ℓ h83 c hc f hCont hEquiv ?_ ?_ h₀ hnz
  · intro A h hh
    exact hZero h (hilbertRestriction_eq_one_of_inertia C Ω ℓ A (cyclotomicKernelAut Ω ℓ C h) hh)
  · intro A hA h hh
    exact hZero h (hilbertRestriction_eq_one_above_cyclotomic_prime C Ω ℓ A hA
      (cyclotomicKernelAut Ω ℓ C h) hh)

/-- The large-prime specialization of the weight-62 comparison. -/
theorem notVanishOfCyclotomicClassCharacter62
    (hLarge : 2 ^ 31 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (η : ClassGroup (𝓞 C) →* Multiplicative (ZMod ℓ))
    (ηnz : η ≠ 1)
    (hEquiv : ∀ (g : Ω ≃ₐ[ℚ] Ω) (h : Kern),
      (η (classOfCyclotomicKernel Ω ℓ C (conjugateInKernel (rationalCyclotomicResidue Ω ℓ) g h))).toAdd =
        residualSelmerCharacter Ω ℓ 62 g * (η (classOfCyclotomicKernel Ω ℓ C h)).toAdd) :
    ¬ Vanish Ω ℓ c 62 :=
  notVanishOfCyclotomicClassCharacterAbove83 Ω ℓ C (by omega) c hc η ηnz hEquiv

#print axioms notVanishOfCyclotomicClassCharacterAbove83
#print axioms notVanishOfCyclotomicClassCharacter62

end

end K124
