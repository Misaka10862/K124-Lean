import CyclotomicPlusClassEndpoint
import Fermat.FourHundredNinetyOne.SinnottKummer

open NumberField
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
noncomputable section
namespace K124

theorem plusClassNumber_not_divisible_491 :
    ¬ 491 ∣ classNumber (maximalRealSubfield (CyclotomicField 491 ℚ)) := by
  let K := CyclotomicField 491 ℚ
  let : Fact (Nat.Prime 491) := ⟨by norm_num⟩
  let : NeZero (491 : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {491} ℚ K := CyclotomicField.isCyclotomicExtension 491 ℚ
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {491}) ⟨491, by simp, by decide⟩
  exact Fermat.FourHundredNinetyOne.SinnottKummer.not_dvd_classNumber (IsCyclotomicExtension.zeta_spec 491 ℚ K)

/-- The listed primes have a kernel-checked real class number certificate. -/
def certifiedLargePlusPrimes : Finset ℕ := {491}

theorem canonicalClassWeight63Vanishes_certified (p : ℕ) [Fact p.Prime]
    (h : p ∈ certifiedLargePlusPrimes) : canonicalClassWeight63Vanishes p := by
  have he : p = 491 := by simpa [certifiedLargePlusPrimes] using h
  subst p
  exact canonicalClassWeight63Vanishes_of_plus _ (by decide) plusClassNumber_not_divisible_491

theorem etale63ToCyclotomicFieldBrauer_injective_certified (p : ℕ) [Fact p.Prime]
    (hp : 2 < p) (h : p ∈ certifiedLargePlusPrimes) : Function.Injective (etale63ToCyclotomicFieldBrauer p) :=
  (cyclotomicCover_generic_Brauer_injective p hp).comp
    (etale63ToCoverBrauer_injective_of_classWeight p (canonicalClassWeight63Vanishes_certified p h))

#print axioms plusClassNumber_not_divisible_491
#print axioms canonicalClassWeight63Vanishes_certified
#print axioms etale63ToCyclotomicFieldBrauer_injective_certified
end K124
