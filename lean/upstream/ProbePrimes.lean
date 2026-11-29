import GaussianField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

namespace K124

open NumberField
open scoped Cyclotomic

private theorem orderTwoOfSquare {M : Type*} [Monoid M] {x : M}
    (hsq : x ^ 2 = 1) (hne : x ≠ 1) : orderOf x = 2 := by
  refine (orderOf_eq_iff (by decide : 0 < 2)).2 ⟨hsq, ?_⟩
  intro n hn hpos
  have heq : n = 1 := by omega
  subst n
  simpa using hne

/-- The trial prime 3 in the Gaussian field is unramified with residue degree 2. -/
theorem gaussianPrimeThree :
    (Ideal.span ({((3 : ℕ) : ℤ)} : Set ℤ)).inertiaDegIn (𝓞 GaussianField) = 2 ∧
    (Ideal.span ({((3 : ℕ) : ℤ)} : Set ℤ)).ramificationIdxIn (𝓞 GaussianField) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h : ¬ (3 : ℕ) ∣ 4 := by decide
  constructor
  · rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd 3 GaussianField h]
    exact orderTwoOfSquare (x := (3 : ZMod 4)) (by decide) (by decide)
  · exact IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd 3 GaussianField h

noncomputable section

/-- The third cyclotomic field is the Eisenstein field. -/
abbrev EisensteinCyclotomicField := CyclotomicField 3 ℚ

instance eisensteinCyclotomic :
    IsCyclotomicExtension {3} ℚ EisensteinCyclotomicField := by
  letI : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension (n := 3) (K := ℚ)

/-- Both Eisenstein trial primes are unramified with residue degree 2. -/
theorem eisensteinPrimesTwoAndFive :
    ∀ q ∈ ({2, 5} : Set ℕ),
      (Ideal.span ({(q : ℤ)} : Set ℤ)).inertiaDegIn (𝓞 EisensteinCyclotomicField) = 2 ∧
      (Ideal.span ({(q : ℤ)} : Set ℤ)).ramificationIdxIn (𝓞 EisensteinCyclotomicField) = 1 := by
  intro q hq
  have cases : q = 2 ∨ q = 5 := by simpa using hq
  have prime : q.Prime := by rcases cases with rfl | rfl <;> decide
  have : Fact q.Prime := ⟨prime⟩
  have h : ¬ q ∣ 3 := by rcases cases with rfl | rfl <;> decide
  constructor
  · rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd q EisensteinCyclotomicField h]
    rcases cases with rfl | rfl <;> apply orderTwoOfSquare <;> decide
  · exact IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd q EisensteinCyclotomicField h

#print axioms gaussianPrimeThree
#print axioms eisensteinPrimesTwoAndFive

end

end K124
