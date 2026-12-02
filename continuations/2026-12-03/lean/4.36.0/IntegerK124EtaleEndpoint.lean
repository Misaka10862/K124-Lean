import IntegerK124OddModEndpoint
import EtaleCyclotomicTwist

set_option linter.concreteInstances false
set_option linter.style.haveILetI false

namespace K124

/-- The actual mod-ℓ Quillen-to-étale comparison needs only injectivity.
At ℓ=3 this also eliminates the rational-rank input from the final deduction. -/
theorem integerK124SubsingletonOfEtaleComparisonsWithoutRationalVanishing
    (hfg : AddGroup.FG IntegerK124)
    (hTwo : ∀ x : IntegerK124, (2 : ℕ) • x = 0 → x = 0)
    (comparison : ∀ (ℓ : ℕ) [Fact ℓ.Prime], 2 < ℓ →
      NsmulQuotient ℓ IntegerK124 →+ integerEtaleH2Twist63 ℓ)
    (hComparison : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hOdd : 2 < ℓ),
      Function.Injective (comparison ℓ hOdd))
    (hEtale : ∀ (ℓ : ℕ) [Fact ℓ.Prime], 2 < ℓ →
      Subsingleton (integerEtaleH2Twist63 ℓ)) :
    Subsingleton IntegerK124 := by
  apply integerK124SubsingletonOfFiniteGenerationAndOddQuotients hfg hTwo
  intro ℓ hPrime hOdd
  let : Fact ℓ.Prime := ⟨hPrime⟩
  exact ⟨fun x y => hComparison ℓ hOdd <| (hEtale ℓ hOdd).elim _ _⟩

#print axioms integerK124SubsingletonOfEtaleComparisonsWithoutRationalVanishing

end K124
