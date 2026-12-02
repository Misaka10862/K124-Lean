import CyclotomicWeightSpaceCore
import CyclotomicClassGroupAction
import FermatPlusClasses

namespace K124
open NumberField NumberField.IsCMField
open private cyclotomicClassGroupAction_on_image rationalClassAction ringOfIntegersAction
  from CyclotomicClassGroupAction
noncomputable section
set_option maxHeartbeats 1200000

variable (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
  (p : ℕ) [Fact p.Prime] (C : IntermediateField ℚ Ω) [NumberField C]
  [IsCyclotomicExtension {p} ℚ C] [Normal ℚ C]

/-- The actual weight -62 character restricts trivially to complex conjugation,
using the original cyclotomic action and the original residue character. -/
theorem weightNeg62_fixedByCMConjugation [IsCMField C]
    (v : cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω p C)) :
    nsmulQuotientMap p (cmClassConjugation C) v.val = v.val := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  let : IsGalois ℚ Ω := IsAlgClosure.isGalois ℚ Ω
  let s : C ≃ₐ[ℚ] C := (complexConj C).restrictScalars ℚ
  let g := s.liftNormal Ω
  let a := rationalCyclotomicResidue Ω p g
  have hs : s ^ 2 = 1 := by
    apply AlgEquiv.ext
    intro x
    change complexConj C (complexConj C x) = x
    exact complexConj_apply_apply C x
  have hg : g.restrictNormal C = s := s.restrict_liftNormal Ω
  have ha : a ^ 2 = 1 := by
    change (rationalCyclotomicResidue Ω p g) ^ 2 = 1
    rw [rationalResidue_eq_galEquivZMod p C, hg, ← map_pow, hs, map_one]
  have ha62 : a ^ (-(62 : ℤ)) = 1 := by
    rw [zpow_neg]
    change (a ^ ((2 : ℕ) * 31))⁻¹ = 1
    rw [pow_mul, ha, one_pow, inv_one]
  have hv := v.property a
  rw [ha62, Units.val_one, one_smul] at hv
  change cyclotomicClassGroupAction Ω p C (rationalCyclotomicResidue Ω p g) v.val = v.val at hv
  rw [cyclotomicClassGroupAction_on_image] at hv
  change classGroupResidueEquiv p C (ClassGroup.mulEquiv
    (RingOfIntegers.mapRingEquiv (g.restrictNormal C).toRingEquiv)) v.val = v.val at hv
  rw [hg] at hv
  obtain ⟨u,hu⟩ := classGroupResidue_surjective p C v.val
  rw [← hu] at hv ⊢
  exact hv

/-- Uniform class-field step for any odd prime satisfying the plus-class-number criterion. -/
theorem cyclotomicWeightNeg62_zero_of_plusClassNumber [IsCMField C] (hp : 2 < p)
    (hplus : ¬ p ∣ classNumber (maximalRealSubfield C))
    (v : cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω p C)) : v = 0 := by
  apply Subtype.ext
  exact cmFixedResidueClass_eq_zero C p hp hplus v.val (weightNeg62_fixedByCMConjugation Ω p C v)

/-- For all odd coefficient primes below 100 the canonical weight -62
component vanishes without a spectral comparison input. -/
theorem cyclotomicWeightNeg62_zero_below100 (hp : 2 < p) (h100 : p < 100)
    (v : cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω p C)) : v = 0 := by
  let : IsCMField C := IsCyclotomicExtension.Rat.isCMField C (S := {p}) ⟨p, by simp, hp⟩
  apply Subtype.ext
  exact cmFixedResidueClass_eq_zero_below100 p hp h100 C v.val
    (weightNeg62_fixedByCMConjugation Ω p C v)

#print axioms weightNeg62_fixedByCMConjugation
#print axioms cyclotomicWeightNeg62_zero_of_plusClassNumber
#print axioms cyclotomicWeightNeg62_zero_below100
end
end K124
