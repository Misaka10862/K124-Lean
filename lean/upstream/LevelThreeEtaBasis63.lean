import LevelThreeEtaCuspMonomials
import LevelThreeFourierSpan

namespace K124

open UpperHalfPlane CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ModularForm

/-- The twenty eta monomials span the space of actual weight-63
level-three cusp forms with the odd character. -/
theorem levelThreeEtaFormsSpanWeight63
    (f : CuspForm (Gamma1 3 : Subgroup (GL (Fin 2) ℝ)) 63)
    (hf : HasChar 63 levelThreeOddCharacter f) :
    ∃ x : Fin 20 → ℂ, f = ∑ j, x j • levelThreeWeight63EtaForms j :=
  levelThreeCuspSpanOfOrders (by decide) hf levelThreeWeight63EtaForms
    levelThreeWeight63EtaFormsHasChar levelThreeWeight63EtaFormsOrder

#print axioms levelThreeEtaFormsSpanWeight63

end K124
