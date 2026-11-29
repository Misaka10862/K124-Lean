import FiniteUnitaryProbeInsertion
import UnitaryProbeLocalDistinct

/-! A complete local list of stored neighbors provides the reindexing for
the actual finite-adelic operator. -/

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain HeightOneSpectrum Matrix Formalism.UG
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af.Bc

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K] [IsCMField K]
variable (q : ℕ) (hq : q ≠ 0) (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime)

local notation "v" => principalProbePlace K q hq hp
local notation "hv" => principalProbePlace_conjugation q hq hp
local notation "S" => finiteUnitaryStandardLevel K 3

theorem storedAdelicHeckeReindex {b : ℤ} {n m : ℕ} (T : NeighborTable b n m)
    (e : Coeff b ≃+* 𝓞 K)
    (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
    (hT : T.hasScaledUnitaryNumerators q) (hBasis : HasIntegralWittBasisAt v hv)
    (hDistinct : T.noDuplicateCosets q)
    (hComplete : Function.Surjective (storedLocalHeckeEmbedding q hq hp T e he hT hBasis hDistinct)) :
    let r := fun i : Fin n => adelicInverseRepresentative e he q hq (T.numerator i) (hT i)
    ∃ (perm : S → Equiv.Perm (Fin n)) (factor : S → Fin n → S),
      ∀ (l : S) (i : Fin n), (l : finU K 3) * r i = r (perm l i) * (factor l i : finU K 3) := by
  let step := probeLocalStep q hq hp hBasis
  let a := finiteUnitaryInsertAtFixedProbe v hv step
  let r (i : Fin n) := adelicInverseRepresentative e he q hq (T.numerator i) (hT i)
  let localRep (i : Fin n) := probeLocalInverseRepresentative q hq hp e he (T.numerator i) (hT i)
  have hStep : finiteUnitaryAtFixedProbe v hv a = step := finiteUnitaryAtFixedProbe_insert v hv step
  have hRep (i : Fin n) : finiteUnitaryAtFixedProbe v hv (r i) = localRep i := by
    apply Subtype.ext
    apply Units.ext
    rw [finiteUnitaryAtFixedProbe_val]
    exact (rationalUnitaryAtProbe_matches_finiteAdeles v hv
      ((rationalRepresentative (coefficientEmbedding e) he q hq (T.numerator i) (hT i))⁻¹)).symm
  change ∃ (perm : S → Equiv.Perm (Fin n)) (factor : S → Fin n → S),
    ∀ (l : S) (i : Fin n), (l : finU K 3) * r i = r (perm l i) * (factor l i : finU K 3)
  refine finiteUnitaryHeckeReindex_of_probe v hv a r
    (finiteUnitaryInsertAtFixedProbe_away v hv step)
    (finiteUnitaryIntegralAtFixedProbe_lift v hv) ?_ ?_ ?_ ?_
  · intro i
    apply (finiteUnitaryAwayLevel_mem_iff v).mpr
    intro w hw
    exact inverseRepresentative_integralAway e he q hq (T.numerator i) (hT i) w
      (fun h => hw ((q_mem_asIdeal_iff_principalProbePlace K q hq hp w).mp h))
  · intro i
    rw [hStep, hRep i]
    exact inverseRepresentative_mem_probeLocalDoubleCoset q hq hp hBasis e he (T.numerator i) (hT i)
  · intro i j h
    change (finiteUnitaryAtFixedProbe v hv (r i) : StandardUnitaryThree (cmConjAtFixedCompletion v hv)
      ⧸ standardCompletionLevel3 (cmConjAtFixedCompletion v hv)) =
        finiteUnitaryAtFixedProbe v hv (r j) at h
    apply probeLocalCosets_injective q hq hp T e he hT hDistinct
    rwa [hRep i, hRep j] at h
  · intro g hg
    rw [hStep] at hg
    obtain ⟨i, hi⟩ := hComplete ⟨g, ⟨g, hg, rfl⟩⟩
    refine ⟨i, ?_⟩
    rw [hRep i]
    exact congrArg Subtype.val hi

#print axioms storedAdelicHeckeReindex

end

end K124.UnitaryNeighbors
