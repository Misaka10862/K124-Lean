import UnitaryStoredHeckeActionMatrix
import HeckeAction3FastRowsExact

/-! The complete probe-3 action matrix on the actual negative form space. -/

namespace K124.UnitaryNeighbors.Probe3

open NumberField InfinitePlace UnitaryPolynomial HeckeEvaluationCoordinates
open UpperTheory.V

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 12000

theorem certifiedActionMatrix62 (w : {v : InfinitePlace GaussianField // IsComplex v}) :
    GaussianPair.action.map (Int.castRingHom ℂ) = evaluationMatrix
      ((GaussianStoredEvaluation.evaluate w).comp ((3 : ℂ) ^ 122 • heckeNegative62 w.val))
      (GaussianStoredEvaluation.seed w) :=
  actionMatrix62_of_rows w StoredActionRows3.entries

#print axioms certifiedActionMatrix62

end

end K124.UnitaryNeighbors.Probe3
