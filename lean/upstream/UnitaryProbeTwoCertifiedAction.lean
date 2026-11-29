import UnitaryStoredHeckeActionMatrix
import HeckeAction2FastRowsExact

/-! The complete probe-2 action matrix on the actual negative form space. -/

namespace K124.UnitaryNeighbors.Probe2

open NumberField InfinitePlace UnitaryPolynomial HeckeEvaluationCoordinates
open UpperTheory.V

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 12000

/-- The saved entries realize the scaled adelic operator on the proved basis. -/
theorem certifiedActionMatrix62 (w : {v : InfinitePlace (Kstar 3) // IsComplex v}) :
    EisensteinRecovery.action2.map (Int.castRingHom ℂ) = evaluationMatrix
      ((EisensteinStoredEvaluation.evaluate w).comp ((2 : ℂ) ^ 122 • heckeNegative62 w.val))
      (EisensteinStoredEvaluation.seed w) :=
  actionMatrix62_of_rows w StoredActionRows2.entries

#print axioms certifiedActionMatrix62

end

end K124.UnitaryNeighbors.Probe2
