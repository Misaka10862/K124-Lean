import LevelThreeEtaTableArithmetic

namespace K124

open UpperTheory.V.Af

theorem eisenstein63FourierSpanVerified (f : Newform 63) (hM : f.M = 3) :
    ∃ v : Fin 20 → ℂ, ∀ n ≤ 5 * 20, f.a n = evaluateFourier Eisenstein63Fourier.basis v n :=
  levelThreeNewformFourierSpanOfSpanningForms (by decide) levelThreeOddCharacter_odd
    levelThreeWeight63EtaForms levelThreeWeight63EtaFormsHasChar levelThreeEtaFormsSpanWeight63
    Eisenstein63Fourier.basis levelThreeEta63Coordinate levelThreeEta63MatchesFourierTable f hM

theorem eisenstein125FourierSpanVerified (f : Newform 125) (hM : f.M = 3) :
    ∃ v : Fin 40 → ℂ, ∀ n ≤ 5 * 40, f.a n = evaluateFourier Eisenstein125Fourier.basis v n :=
  levelThreeNewformFourierSpanOfSpanningForms (by decide) levelThreeOddCharacter_odd
    levelThreeWeight125EtaForms levelThreeWeight125EtaFormsHasChar levelThreeEtaFormsSpanWeight125
    Eisenstein125Fourier.basis levelThreeEta125Coordinate levelThreeEta125MatchesFourierTable f hM

#print axioms eisenstein63FourierSpanVerified
#print axioms eisenstein125FourierSpanVerified

end K124
