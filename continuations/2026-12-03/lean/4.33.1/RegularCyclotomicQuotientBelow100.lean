import RegularCyclotomicQuotient
import KummerCriterion.BernoulliFast.PrimesUpTo100

namespace K124
open NumberField

private theorem regularPrimeBelow100OutsideThree
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (h100 : p < 100)
    (h37 : p ≠ 37) (h59 : p ≠ 59) (h67 : p ≠ 67) : IsRegularPrime p := by
  let good : List ℕ := [3,5,7,11,13,17,19,23,29,31,41,43,47,53,61,71,73,79,83,89,97]
  have split : ∀ n : Fin 100, n.val.Prime → 2 < n.val → n.val ≠ 37 → n.val ≠ 59 →
      n.val ≠ 67 → n.val ∈ good := by decide
  have hn := split ⟨p,h100⟩ Fact.out hp h37 h59 h67
  change p ∈ good at hn
  simp only [good, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact KummerCriterion.isRegularPrime_three_lt100
  · exact KummerCriterion.isRegularPrime_five_lt100
  · exact KummerCriterion.isRegularPrime_seven_lt100
  · exact KummerCriterion.isRegularPrime_eleven_lt100
  · exact KummerCriterion.isRegularPrime_thirteen_lt100
  · exact KummerCriterion.isRegularPrime_seventeen_lt100
  · exact KummerCriterion.isRegularPrime_nineteen_lt100
  · exact KummerCriterion.isRegularPrime_twentythree_lt100
  · exact KummerCriterion.isRegularPrime_twentynine_lt100
  · exact KummerCriterion.isRegularPrime_thirtyone_lt100
  · exact KummerCriterion.isRegularPrime_fortyone_lt100
  · exact KummerCriterion.isRegularPrime_fortythree_lt100
  · exact KummerCriterion.isRegularPrime_fortyseven_lt100
  · exact KummerCriterion.isRegularPrime_fiftythree_lt100
  · exact KummerCriterion.isRegularPrime_sixtyone_lt100
  · exact KummerCriterion.isRegularPrime_seventyone_lt100
  · exact KummerCriterion.isRegularPrime_seventythree_lt100
  · exact KummerCriterion.isRegularPrime_seventynine_lt100
  · exact KummerCriterion.isRegularPrime_eightythree_lt100
  · exact KummerCriterion.isRegularPrime_eightynine_lt100
  · exact KummerCriterion.isRegularPrime_ninetyseven_lt100

/-- Every odd coefficient prime below 100 outside the three known irregular
primes has zero full cyclotomic residue class group, independently of spectra. -/
theorem cyclotomicResidueQuotientSubsingletonBelow100
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (h100 : p < 100)
    (h37 : p ≠ 37) (h59 : p ≠ 59) (h67 : p ≠ 67)
    (C : Type) [Field C] [NumberField C] [IsCyclotomicExtension {p} ℚ C] :
    Subsingleton (NsmulQuotient p (Additive (ClassGroup (𝓞 C)))) :=
  cyclotomicResidueQuotientSubsingletonOfRegularPrime p C
    (regularPrimeBelow100OutsideThree p hp h100 h37 h59 h67)

#print axioms cyclotomicResidueQuotientSubsingletonBelow100
end K124
