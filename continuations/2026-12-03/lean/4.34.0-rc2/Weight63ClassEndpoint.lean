import GaloisClassDescent
import Weight63FixedField
import CyclotomicPlusClassEndpoint

open NumberField
noncomputable section
namespace K124

def canonicalWeight63Field (p : ℕ) [Fact p.Prime] : IntermediateField ℚ (CyclotomicField p ℚ) := by
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := CyclotomicField.isCyclotomicExtension p ℚ
  exact weight63FixedField p (CyclotomicField p ℚ)

/-- Norm descent from the character kernel for the actual cyclotomic class group. -/
theorem canonicalClassWeight63Vanishes_of_characterField (p : ℕ) [Fact p.Prime]
    (hc : ¬ p ∣ classNumber (canonicalWeight63Field p)) : canonicalClassWeight63Vanishes p := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let F := weight63FixedField p K
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
  intro z hz
  apply fixed_class_mod_prime_eq_zero F p (weight63_relative_prime_to_degree p K) hc z
  intro σ
  have h := hz (σ.restrictScalars ℚ)
  rw [weight63_character_on_relativeAut p K σ, Units.val_one, ZMod.val_one, one_nsmul] at h
  exact h

/-- Only primes dividing both class numbers require a further class input. -/
theorem integerK124Subsingleton_of_detection_and_characterField_exceptions
    (hfg : AddGroup.FG IntegerK124)
    (hTwo : ∀ x : IntegerK124, (2 : ℕ) • x = 0 → x = 0)
    (comp : ∀ p : ℕ, [Fact p.Prime] → 2 < p → NsmulQuotient p IntegerK124 →+ integerEtaleH2Twist63 p)
    (hinj : ∀ (p : ℕ) [Fact p.Prime] (hp : 2 < p), Function.Injective (comp p hp))
    (hfield : ∀ (p : ℕ) [Fact p.Prime], 2 < p → fieldEtaleBrauerDetectedAway p)
    (hex : ∀ (p : ℕ) [Fact p.Prime], 100 ≤ p → ¬ IsRegularPrime p →
      p ∣ classNumber (maximalRealSubfield (CyclotomicField p ℚ)) →
      p ∣ classNumber (canonicalWeight63Field p) → canonicalClassWeight63Vanishes p) :
    Subsingleton IntegerK124 := by
  apply integerK124Subsingleton_of_field_detection_and_exceptional_classes hfg hTwo comp hinj hfield
  intro p _ hlarge hirr hplus
  by_cases h : p ∣ classNumber (canonicalWeight63Field p)
  · exact hex p hlarge hirr hplus h
  · exact canonicalClassWeight63Vanishes_of_characterField p h

#print axioms canonicalClassWeight63Vanishes_of_characterField
#print axioms integerK124Subsingleton_of_detection_and_characterField_exceptions
end K124
