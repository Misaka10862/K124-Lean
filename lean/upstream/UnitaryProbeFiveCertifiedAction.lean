import UnitaryStoredHeckeActionMatrix
import HeckeAction5FastRowsExact

/-! The complete probe-5 action matrix on the actual negative form space. -/

namespace K124.UnitaryNeighbors.Probe5

open NumberField InfinitePlace UnitaryPolynomial HeckeEvaluationCoordinates
open UpperTheory.V

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 12000

theorem certifiedActionMatrix62 (w : {v : InfinitePlace (Kstar 3) // IsComplex v}) :
    EisensteinRecovery.action5.map (Int.castRingHom ℂ) = evaluationMatrix
      ((EisensteinStoredEvaluation.evaluate w).comp ((5 : ℂ) ^ 122 • heckeNegative62 w.val))
      (EisensteinStoredEvaluation.seed w) :=
  actionMatrix62_of_rows w StoredActionRows5.entries

#print axioms certifiedActionMatrix62

end

end K124.UnitaryNeighbors.Probe5
