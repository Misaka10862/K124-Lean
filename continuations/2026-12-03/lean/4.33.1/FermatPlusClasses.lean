import Fermat.ThirtySeven.SinnottKummer
import Fermat.FiftyNine.SinnottKummer
import Fermat.SixtySeven.SinnottKummer
import CMClassNorm
import RegularCyclotomicQuotientBelow100

namespace K124

open NumberField
noncomputable section

/-- At any odd prime below 100, conjugation-fixed classes vanish in the
actual mod-prime class group. The three irregular primes use the verified
Sinnott--Kummer theorems for the maximal real field. -/
theorem cmFixedResidueClass_eq_zero_below100
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (h100 : p < 100)
    (K : Type) [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
    (v : NsmulQuotient p (Additive (ClassGroup (𝓞 K))))
    (hfix : nsmulQuotientMap p (cmClassConjugation K) v = v) : v = 0 := by
  by_cases e37 : p = 37
  · subst p
    apply cmFixedResidueClass_eq_zero K 37 hp _ v hfix
    exact Fermat.ThirtySeven.SinnottKummer.not_dvd_classNumber (IsCyclotomicExtension.zeta_spec 37 ℚ K)
  by_cases e59 : p = 59
  · subst p
    apply cmFixedResidueClass_eq_zero K 59 hp _ v hfix
    exact Fermat.FiftyNine.SinnottKummer.not_dvd_classNumber (IsCyclotomicExtension.zeta_spec 59 ℚ K)
  by_cases e67 : p = 67
  · subst p
    apply cmFixedResidueClass_eq_zero K 67 hp _ v hfix
    exact Fermat.SixtySeven.SinnottKummer.not_dvd_classNumber (IsCyclotomicExtension.zeta_spec 67 ℚ K)
  exact (cyclotomicResidueQuotientSubsingletonBelow100 p hp h100 e37 e59 e67 K).elim _ _

#print axioms Fermat.ThirtySeven.SinnottKummer.not_dvd_classNumber
#print axioms Fermat.FiftyNine.SinnottKummer.not_dvd_classNumber
#print axioms Fermat.SixtySeven.SinnottKummer.not_dvd_classNumber
#print axioms cmFixedResidueClass_eq_zero_below100
end
end K124
