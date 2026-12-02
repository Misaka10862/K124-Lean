import QuillenFreeZ
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option linter.concreteInstances false
set_option linter.style.haveILetI false

namespace K124

/-- The degree-124 Quillen group is trivial if its finite order has no
two-primary part and no odd prime divisor. -/
theorem integerK124SubsingletonOfPrimeExclusion [Finite IntegerK124]
    (atTwo : ¬ 2 ∣ Nat.card IntegerK124)
    (atOdd : ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → ¬ ℓ ∣ Nat.card IntegerK124) :
    Subsingleton IntegerK124 := by
  have hOne : Nat.card IntegerK124 = 1 := by
    by_contra h
    obtain ⟨ℓ, hp, hd⟩ := Nat.exists_prime_and_dvd h
    rcases lt_or_eq_of_le hp.two_le with hlt | heq
    · exact atOdd ℓ hp hlt hd
    · subst ℓ
      exact atTwo hd
  exact (Nat.card_eq_one_iff_unique.mp hOne).1

#print axioms integerK124SubsingletonOfPrimeExclusion

end K124
