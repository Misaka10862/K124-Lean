import IntegerK124PrimeExclusion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Localization.BaseChange

set_option linter.concreteInstances false
set_option linter.style.haveILetI false

namespace K124

open scoped TensorProduct

/-- Finite generation and a trivial rationalization imply finiteness of the
actual degree-124 Quillen group. -/
theorem integerK124FiniteOfRationalVanishing
    (hfg : AddGroup.FG IntegerK124)
    (hQ : Subsingleton (ℚ ⊗[ℤ] IntegerK124)) : Finite IntegerK124 := by
  letI : Module.Finite ℤ IntegerK124 := Module.Finite.iff_addGroup_fg.mpr hfg
  apply Module.finite_of_fg_torsion IntegerK124
  intro x
  obtain ⟨r, hr, hx⟩ := (IsLocalizedModule.subsingleton_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ IntegerK124 1)).mp hQ x
  exact ⟨⟨r, hr⟩, hx⟩

/-- Once the group is finite, absence of elements of order two excludes two
from its order. -/
theorem integerK124TwoNotDvdOfNoTwoTorsion [Finite IntegerK124]
    (hTwo : ∀ x : IntegerK124, (2 : ℕ) • x = 0 → x = 0) :
    ¬ 2 ∣ Nat.card IntegerK124 := by
  intro hd
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI := Fintype.ofFinite (Multiplicative IntegerK124)
  have hc : 2 ∣ Fintype.card (Multiplicative IntegerK124) := by
    rw [Fintype.card_eq_nat_card]
    exact hd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 hc
  have hx2 : (2 : ℕ) • x.toAdd = 0 := by
    change x ^ 2 = 1
    rw [← hx, pow_orderOf_eq_one]
  have hx1 : x = 1 := hTwo x.toAdd hx2
  simp [hx1] at hx

/-- The rational vanishing, finite generation and prime exclusions suffice
for triviality of the concrete group. -/
theorem integerK124SubsingletonOfRationalVanishingAndPrimeExclusion
    (hfg : AddGroup.FG IntegerK124)
    (hQ : Subsingleton (ℚ ⊗[ℤ] IntegerK124))
    (hTwo : ∀ x : IntegerK124, (2 : ℕ) • x = 0 → x = 0)
    (hOdd : ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → ¬ ℓ ∣ Nat.card IntegerK124) :
    Subsingleton IntegerK124 := by
  let : Finite IntegerK124 := integerK124FiniteOfRationalVanishing hfg hQ
  exact integerK124SubsingletonOfPrimeExclusion (integerK124TwoNotDvdOfNoTwoTorsion hTwo) hOdd

#print axioms integerK124FiniteOfRationalVanishing
#print axioms integerK124TwoNotDvdOfNoTwoTorsion
#print axioms integerK124SubsingletonOfRationalVanishingAndPrimeExclusion

end K124
