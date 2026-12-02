import GroundTheory.GlobalFields.SemilocalAlgebras.Galois
import CyclotomicKernelFixedField
import PrimeIdealClassCore
import ClassGroupResidueAction

namespace K124

open NumberField IsDedekindDomain
open scoped Pointwise nonZeroDivisors

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

noncomputable section

private def ringOfIntegersAction {K C : Type} [Field K] [Field C] [Algebra K C] :
    (C ≃ₐ[K] C) →* (𝓞 C ≃+* 𝓞 C) where
  toFun g := RingOfIntegers.mapRingEquiv g.toRingEquiv
  map_one' := by
    apply RingEquiv.ext
    intro x
    exact RingOfIntegers.ext rfl
  map_mul' g h := by
    apply RingEquiv.ext
    intro x
    exact RingOfIntegers.ext rfl

variable (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
  (ℓ : ℕ) [Fact ℓ.Prime] (C : IntermediateField ℚ Ω) [NumberField C]
  [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]

local notation "Q" => ClassGroupModPrime ℓ C

private def rationalClassAction : (Ω ≃ₐ[ℚ] Ω) →* (Q ≃ₗ[ZMod ℓ] Q) :=
  (classGroupResidueAction ℓ C).comp (classGroupRingAction.comp
    (ringOfIntegersAction.comp (AlgEquiv.restrictNormalHom C)))

private theorem rationalClassActionTrivialOnKernel :
    (rationalCyclotomicResidue Ω ℓ).ker ≤ (rationalClassAction Ω ℓ C).ker := by
  intro g hg
  have hgFix : g ∈ C.fixingSubgroup := by
    rw [← rationalCyclotomicKernel_eq_fixingSubgroup Ω ℓ C]
    exact hg
  have hg1 : g.restrictNormal C = 1 := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (AlgEquiv.restrictNormal_commutes g C x).trans
      ((IntermediateField.mem_fixingSubgroup_iff C g).mp hgFix x x.property)
  apply MonoidHom.mem_ker.mpr
  change classGroupResidueAction ℓ C (classGroupRingAction (ringOfIntegersAction (g.restrictNormal C))) = 1
  rw [hg1, map_one, map_one, map_one]

/-- The natural action on the mod-prime class group transported to
the units of the residual field by the cyclotomic character. -/
def cyclotomicClassGroupAction : (ZMod ℓ)ˣ →* (Q ≃ₗ[ZMod ℓ] Q) :=
  let π := rationalCyclotomicResidue Ω ℓ
  let e := QuotientGroup.quotientKerEquivOfSurjective π (rationalCyclotomicResidue_surjective Ω ℓ)
  (QuotientGroup.lift π.ker (rationalClassAction Ω ℓ C)
    (rationalClassActionTrivialOnKernel Ω ℓ C)).comp e.symm.toMonoidHom

private theorem cyclotomicClassGroupAction_on_image (g : Ω ≃ₐ[ℚ] Ω) :
    cyclotomicClassGroupAction Ω ℓ C (rationalCyclotomicResidue Ω ℓ g) =
      rationalClassAction Ω ℓ C g := by
  let π := rationalCyclotomicResidue Ω ℓ
  let e := QuotientGroup.quotientKerEquivOfSurjective π (rationalCyclotomicResidue_surjective Ω ℓ)
  have he : e (QuotientGroup.mk g) = π g := rfl
  change (QuotientGroup.lift π.ker (rationalClassAction Ω ℓ C)
    (rationalClassActionTrivialOnKernel Ω ℓ C)) (e.symm (π g)) = _
  rw [← he, e.symm_apply_apply]
  rfl

theorem cyclotomicClassGroupAction_on_prime_class (g : Ω ≃ₐ[ℚ] Ω)
    (v : HeightOneSpectrum (𝓞 C)) :
    classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass ((g.restrictNormal C) • v))) =
      cyclotomicClassGroupAction Ω ℓ C (rationalCyclotomicResidue Ω ℓ g)
        (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass v))) := by
  rw [cyclotomicClassGroupAction_on_image]
  let r := g.restrictNormal C
  let e : 𝓞 C ≃+* 𝓞 C := RingOfIntegers.mapRingEquiv r.toRingEquiv
  change _ = classGroupResidueEquiv ℓ C (ClassGroup.mulEquiv e)
    (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass v)))
  rw [classGroupResidueEquiv_on_class]
  apply congrArg (fun a : ClassGroup (𝓞 C) => classGroupResidue ℓ C (Additive.ofMul a))
  symm
  apply classGroupMulEquiv_mk0
  change r • v.asIdeal = v.asIdeal.map e.toRingHom
  rw [Ideal.pointwise_smul_def]
  rfl

#print axioms cyclotomicClassGroupAction_on_prime_class

end

end K124
