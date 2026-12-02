import CyclotomicFieldDetectionEndpoint

open NumberField IsCMField
noncomputable section
namespace K124

/-- Even cyclotomic characters are trivial on complex conjugation, so only
primes dividing the real cyclotomic class number require a class certificate. -/
theorem canonicalClassWeight63Vanishes_of_plus (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hplus : ¬ p ∣ classNumber (maximalRealSubfield (CyclotomicField p ℚ))) :
    canonicalClassWeight63Vanishes p := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, by simp, hp⟩
  let : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  intro z hz
  apply cmFixedResidueClass_eq_zero K p hp hplus z
  have h := hz ((complexConj K).restrictScalars ℚ)
  change nsmulQuotientMap p (cmClassConjugation K) z =
    ((((cmDeckCharacter (K := K) p)⁻¹)^62 : (ZMod p)ˣ) : ZMod p).val • z at h
  rwa [inv_pow, cmDeckCharacter_pow62, inv_one, Units.val_one, ZMod.val_one, one_nsmul] at h

theorem etale63ToCyclotomicFieldBrauer_injective_of_plus (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hplus : ¬ p ∣ classNumber (maximalRealSubfield (CyclotomicField p ℚ))) :
    Function.Injective (etale63ToCyclotomicFieldBrauer p) :=
  (cyclotomicCover_generic_Brauer_injective p hp).comp
    (etale63ToCoverBrauer_injective_of_classWeight p (canonicalClassWeight63Vanishes_of_plus p hp hplus))

theorem integerK124Subsingleton_of_field_detection_and_exceptional_classes
    (hfg : AddGroup.FG IntegerK124)
    (hTwo : ∀ x : IntegerK124, (2 : ℕ) • x = 0 → x = 0)
    (comp : ∀ p : ℕ, [Fact p.Prime] → 2 < p → NsmulQuotient p IntegerK124 →+ integerEtaleH2Twist63 p)
    (hinj : ∀ (p : ℕ) [Fact p.Prime] (hp : 2 < p), Function.Injective (comp p hp))
    (hfield : ∀ (p : ℕ) [Fact p.Prime], 2 < p → fieldEtaleBrauerDetectedAway p)
    (hClass : ∀ (p : ℕ) [Fact p.Prime], 100 ≤ p → ¬ IsRegularPrime p →
      p ∣ classNumber (maximalRealSubfield (CyclotomicField p ℚ)) → canonicalClassWeight63Vanishes p) :
    Subsingleton IntegerK124 := by
  apply integerK124Subsingleton_of_field_detection_and_high_irregular_classes hfg hTwo comp hinj hfield
  intro p hprime hlarge hirr
  by_cases hplus : p ∣ classNumber (maximalRealSubfield (CyclotomicField p ℚ))
  · exact hClass p hlarge hirr hplus
  · exact canonicalClassWeight63Vanishes_of_plus p (by omega) hplus

#print axioms canonicalClassWeight63Vanishes_of_plus
#print axioms etale63ToCyclotomicFieldBrauer_injective_of_plus
#print axioms integerK124Subsingleton_of_field_detection_and_exceptional_classes
end K124
