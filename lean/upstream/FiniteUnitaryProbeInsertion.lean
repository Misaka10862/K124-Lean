import FiniteUnitaryProbeHecke
import StandardFiniteAdeleUnitaryInsertion

/-! Single-place insertion and the actual integral section for the fixed
completed component of the finite-adelic unitary group. -/

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain HeightOneSpectrum Matrix Formalism.UG
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af.Bc

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K] [IsCMField K]
variable (v : HeightOneSpectrum (𝓞 K)) (hv : cPl v = v)

local notation "σ" => cmConjAtFixedCompletion v hv
local notation "P" => StandardUnitaryThree σ

def finiteUnitaryInsertAtFixedProbe : P →* finU K 3 :=
  StandardFiniteAdeleUnitaryInsertion.insert v σ hv (pLoc_conjFin_at_fixed v hv)

theorem finiteUnitaryAtFixedProbe_insert (g : P) :
    finiteUnitaryAtFixedProbe v hv (finiteUnitaryInsertAtFixedProbe v hv g) = g := by
  apply Subtype.ext
  apply Units.ext
  rw [finiteUnitaryAtFixedProbe_val]
  exact congrArg Units.val
    (StandardFiniteAdeleUnitaryInsertion.cLoc_insert_at v σ hv (pLoc_conjFin_at_fixed v hv) g)

theorem finiteUnitaryInsertAtFixedProbe_away (g : P) :
    finiteUnitaryInsertAtFixedProbe v hv g ∈ finiteUnitaryAwayLevel v := by
  apply (finiteUnitaryAwayLevel_mem_iff v).mpr
  intro w hw
  have hwEval : finiteAdeleMatrixAt K (Fin 3) w
      (finiteUnitaryMatrix K 3 (finiteUnitaryInsertAtFixedProbe v hv g)).val = 1 :=
    congrArg Units.val
      (StandardFiniteAdeleUnitaryInsertion.cLoc_insert_away v σ hv (pLoc_conjFin_at_fixed v hv) g w hw)
  exact ⟨1, by rw [hwEval]; exact map_one _⟩

theorem finiteUnitaryIntegralAtFixedProbe_lift (g : P) (hg : g ∈ standardCompletionLevel3 σ) :
    ∃ x : finU K 3, x ∈ finiteUnitaryStandardLevel K 3 ∧ finiteUnitaryAtFixedProbe v hv x = g := by
  let x := finiteUnitaryInsertAtFixedProbe v hv g
  have hProbe : finiteUnitaryAtFixedProbe v hv x = g := finiteUnitaryAtFixedProbe_insert v hv g
  refine ⟨x, (finiteUnitaryStandardLevel_probe_iff v hv x).mpr
    ⟨finiteUnitaryInsertAtFixedProbe_away v hv g, hProbe.symm ▸ hg⟩, hProbe⟩

#print axioms finiteUnitaryAtFixedProbe_insert
#print axioms finiteUnitaryInsertAtFixedProbe_away
#print axioms finiteUnitaryIntegralAtFixedProbe_lift

end

end K124.UnitaryNeighbors
