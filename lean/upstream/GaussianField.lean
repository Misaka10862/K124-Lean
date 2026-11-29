import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

namespace K124

noncomputable section

open NumberField
open scoped Cyclotomic

/-- The fourth cyclotomic field, with its specified primitive fourth root. -/
abbrev GaussianField := CyclotomicField 4 ℚ

instance gaussianCyclotomic : IsCyclotomicExtension {4} ℚ GaussianField := by
  letI : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension (n := 4) (K := ℚ)

def gaussianI : GaussianField := IsCyclotomicExtension.zeta 4 ℚ GaussianField

theorem gaussianI_primitive : IsPrimitiveRoot gaussianI 4 :=
  IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField

theorem gaussianI_sq : gaussianI ^ 2 = -1 := by
  have h : (gaussianI ^ 2) ^ 2 = (1 : GaussianField) ^ 2 := by
    rw [← pow_mul]
    simpa using gaussianI_primitive.pow_eq_one
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hpos | hneg
  · exact False.elim ((by decide : ¬ 4 ∣ 2) (gaussianI_primitive.dvd_of_pow_eq_one 2 hpos))
  · exact hneg

theorem gaussianFinrank : Module.finrank ℚ GaussianField = 2 :=
  (IsCyclotomicExtension.Rat.finrank 4 GaussianField).trans (by decide)

theorem gaussianTotallyComplex : IsTotallyComplex GaussianField :=
  IsCyclotomicExtension.Rat.isTotallyComplex GaussianField (n := 4) (by decide)

instance gaussianCM : IsCMField GaussianField :=
  IsCyclotomicExtension.Rat.isCMField GaussianField (S := {4}) ⟨4, by simp, by decide⟩

theorem gaussianDiscriminant : discr GaussianField = -4 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : IsCyclotomicExtension {2 ^ 2} ℚ GaussianField := by
    change IsCyclotomicExtension {4} ℚ GaussianField
    infer_instance
  have h := IsCyclotomicExtension.Rat.discr_prime_pow 2 2 GaussianField
  rw [show (2 ^ 2 : ℕ).totient = 2 by decide] at h
  norm_num at h
  exact h

theorem gaussianClassNumber : classNumber GaussianField = 1 := by
  rw [classNumber_eq_one_iff]
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have hcomplex : InfinitePlace.nrComplexPlaces GaussianField = 1 :=
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two
      (n := 4) (K := GaussianField)).trans (by decide)
  rw [gaussianDiscriminant, gaussianFinrank, hcomplex]
  have hpi := Real.pi_gt_three
  norm_num [Nat.factorial]
  nlinarith [sq_nonneg (Real.pi - 3)]

end

#print axioms gaussianI_sq
#print axioms gaussianDiscriminant
#print axioms gaussianClassNumber

end K124
