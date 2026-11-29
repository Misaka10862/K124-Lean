import UnitaryProbeDoubleCosets

/-! The component at a conjugation-fixed finite place is a homomorphism
from the actual finite-adelic unitary group to its completed unitary group. -/

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain HeightOneSpectrum Matrix Formalism.UG
open GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Global.SemiLocal
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af UpperTheory.V.Af.Bc
open GlobalTheory.PRep GlobalTheory.UnitaryBC

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K] [IsCMField K]

private theorem sameCompletionConjugation {u v : HeightOneSpectrum (𝓞 K)} (h : u = v)
    (hv : cPl v = v) (f : u.adicCompletion K →+* v.adicCompletion K)
    (hc : Continuous f)
    (ha : ∀ x : K, f (algebraMap K (u.adicCompletion K) x) =
      algebraMap K (v.adicCompletion K) (IsCMField.complexConj K x))
    (x : Af K) : f (pLoc K u x) = cmConjAtFixedCompletion v hv (pLoc K v x) := by
  subst u
  have hc' : Continuous (cmConjAtFixedCompletion v hv) := by
    unfold cmConjAtFixedCompletion
    exact continuous_adicCompletionRingHomOf _ _
  have hf : f = cmConjAtFixedCompletion v hv :=
    ringHom_ext_adicCompletion v hc hc' fun t =>
      (ha t).trans (cmConjAtFixedCompletion_above v hv t).symm
  rw [hf]

theorem pLoc_conjFin_at_fixed (v : HeightOneSpectrum (𝓞 K)) (hv : cPl v = v) (x : Af K) :
    pLoc K v (conjFin (IsCMField.complexConj K).toRingEquiv x) =
      cmConjAtFixedCompletion v hv (pLoc K v x) := by
  rw [pLoc_conjFin]
  let c := (IsCMField.complexConj K).toRingEquiv
  exact sameCompletionConjugation (show conjSrc c v = v from hv) hv (conjLoc c v)
    (conjLoc_spec c v).1 (conjLoc_spec c v).2.1 x

/-- Application of the component homomorphism to an actual finite unitary matrix. -/
def finiteUnitaryAtFixedProbe (v : HeightOneSpectrum (𝓞 K)) (hv : cPl v = v) :
    finU K 3 →* StandardUnitaryThree (cmConjAtFixedCompletion v hv) := by
  let p := finiteAdeleMatrixAt K (Fin 3) v
  let π := (Units.map p.toMonoidHom).comp (finiteUnitaryMatrix K 3)
  refine { toFun := fun g => ⟨π g, ?_⟩
           map_one' := Subtype.ext (map_one π)
           map_mul' := fun g h => Subtype.ext (map_mul π g h) }
  let A := (finiteUnitaryMatrix K 3 g).val
  let c := conjFin (IsCMField.complexConj K).toRingEquiv
  have hA : cT c A * A = 1 := GlobalTheory.DefU.ClassFin.cT_pFin g.val
  have hT : p (cT c A) = cT (cmConjAtFixedCompletion v hv) (p A) := by
    ext i j : 1
    exact pLoc_conjFin_at_fixed v hv (A j i)
  change cT (cmConjAtFixedCompletion v hv) (p A) * 1 * p A = 1
  rw [mul_one, ← hT, ← map_mul, hA, map_one]

theorem finiteUnitaryAtFixedProbe_val (v : HeightOneSpectrum (𝓞 K)) (hv : cPl v = v)
    (g : finU K 3) : (finiteUnitaryAtFixedProbe v hv g).val.val =
      finiteAdeleMatrixAt K (Fin 3) v (finiteUnitaryMatrix K 3 g).val := rfl

theorem finiteUnitaryAtFixedProbe_mem_level (v : HeightOneSpectrum (𝓞 K)) (hv : cPl v = v)
    {g : finU K 3} (hg : g ∈ finiteUnitaryStandardLevel K 3) :
    finiteUnitaryAtFixedProbe v hv g ∈ standardCompletionLevel3 (cmConjAtFixedCompletion v hv) := by
  obtain ⟨u, hu⟩ := (finiteUnitaryStandardLevel_mem_iff K 3 g).mp hg v
  exact ⟨u, Units.ext hu⟩

#print axioms pLoc_conjFin_at_fixed
#print axioms finiteUnitaryAtFixedProbe_val
#print axioms finiteUnitaryAtFixedProbe_mem_level

end

end K124.UnitaryNeighbors
