import UnitaryHeckePreservesNegative
import UnitaryStoredHeckeRowComparison
import UnitarySignedOrbitRealLift
import UnitaryStoredEvaluationBases

/-! Identify exact checked rows with the Hecke evaluation matrices on the proved bases. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField InfinitePlace Formalism.UG UnitaryPolynomial
open GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af.Bc
open QuadraticNeighborRowCertificate HeckeEvaluationCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

section General

variable {K : Type} [Field K] [NumberField K] [IsCMField K] {b : ℤ}
variable (e : Coeff b ≃+* 𝓞 K)
variable (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
variable (q : ℕ) (hq : q ≠ 0) (w : {v : InfinitePlace K // IsComplex v})
variable {n m d : ℕ} (T : NeighborTable b n m) (hT : T.hasScaledUnitaryNumerators q)
variable (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime)
variable (hBasis : HasIntegralWittBasisAt (principalProbePlace K q hq hp)
  (principalProbePlace_conjugation q hq hp))
variable (hDistinct : T.noDuplicateCosets q)
variable (hComplete : Function.Surjective (storedLocalHeckeEmbedding q hq hp T e he hT hBasis hDistinct))
variable (hEnum : T.pairingEnumerates) (hPair : T.conjugationMatches q)

theorem storedRightCosetHecke_actionMatrix
    (s : OrbitEvaluationSetup d) (ht : s.termsMatch) (r : ℕ)
    (hNull : s.pointsNull) (hAllowed : s.seedsAllowed r 61)
    (seed : Fin d → negativePolynomialLevelForms K w.val 60)
    (hSeed : ∀ c, (seed c).val.val 1 = diagonalFullQuotientMap r 60
      (signedOrbitClass r 60 ((s.seeds c).toSeed r 61 (hAllowed c))).val)
    (A : Matrix (Fin d) (Fin d) ℤ)
    (hRows : ∀ i c, readZero (storedQuadraticRow s T i) c.val = 2 * A i c) :
    A.map (Int.castRingHom ℂ) = evaluationMatrix ((s.formEvaluation K w 60 hNull).comp
      ((q : ℂ) ^ 122 • storedRightCosetHeckeNegative e he q hq w.val T hT hp hBasis hDistinct
        hComplete hEnum hPair)) seed := by
  ext i c : 1
  let H := storedRightCosetHeckeNegative e he q hq w.val T hT hp hBasis hDistinct hComplete hEnum hPair
  change (A i c : ℂ) = (s.formEvaluation K w 60 hNull) ((q : ℂ) ^ 122 • H (seed c)) i
  rw [map_smul]
  let p := storedSeedLift r 60 (s.seeds c) (hAllowed c)
  have hReal := storedSeedLift_real r 60 (s.seeds c) (hAllowed c)
  have hLift : contractionProjection ℂ 1 60 p = (seed c).val.val 1 :=
    (storedSeedLift_projection r 60 (s.seeds c) (hAllowed c)).trans (hSeed c).symm
  let h := storedAdelicHeckeReindex q hq hp T e he hT hBasis hDistinct hComplete
  symm
  exact storedHeckeEvaluation_eq_archive_entry e he w.val q hq T hT s r i c
    (hNull i) (hAllowed c) ht (seed c).val (hSeed c) p hReal hLift hEnum hPair A (hRows i c)
    h.choose h.choose_spec.choose h.choose_spec.choose_spec

end General

namespace Probe2

open EisensteinStoredEvaluation

def heckeNegative62 (w : InfinitePlace (Kstar 3)) :=
  storedRightCosetHeckeNegative eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
    2 Nat.prime_two.ne_zero w table unitaryNumerators (eisensteinProbeIdeal_prime 2 (.inl rfl))
    (eisensteinProbe_hasWittBasis 2 (.inl rfl)) distinctCosets localHecke_exhaustive
    exhaustivePairing matchedConjugates

theorem heckeNegative62_val (w : InfinitePlace (Kstar 3))
    (f : negativePolynomialLevelForms (Kstar 3) w 60) :
    (heckeNegative62 w f).val = hecke62 w f.val := rfl

theorem actionMatrix62_of_rows (w : {v : InfinitePlace (Kstar 3) // IsComplex v})
    (hRows : ∀ i c, readZero (storedQuadraticRow EisensteinStoredEvaluation.setup table i) c.val =
      2 * EisensteinRecovery.action2 i c) :
    EisensteinRecovery.action2.map (Int.castRingHom ℂ) = evaluationMatrix
      ((EisensteinStoredEvaluation.evaluate w).comp ((2 : ℂ) ^ 122 • heckeNegative62 w.val))
      (EisensteinStoredEvaluation.seed w) := by
  exact storedRightCosetHecke_actionMatrix eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
    2 Nat.prime_two.ne_zero w table unitaryNumerators (eisensteinProbeIdeal_prime 2 (.inl rfl))
    (eisensteinProbe_hasWittBasis 2 (.inl rfl)) distinctCosets localHecke_exhaustive
    exhaustivePairing matchedConjugates setup terms 6 points seeds (seed w)
    (fun c => by unfold seed; apply OrbitEvaluationSetup.seedForm_standardValue)
    EisensteinRecovery.action2 hRows

end Probe2

namespace Probe3

open GaussianStoredEvaluation

def heckeNegative62 (w : InfinitePlace GaussianField) :=
  storedRightCosetHeckeNegative gaussianIntegerCoordinates gaussianIntegerCoordinates_conj
    3 Nat.prime_three.ne_zero w table unitaryNumerators gaussianProbeIdeal_prime
    gaussianProbe_hasWittBasis distinctCosets localHecke_exhaustive exhaustivePairing matchedConjugates

theorem heckeNegative62_val (w : InfinitePlace GaussianField)
    (f : negativePolynomialLevelForms GaussianField w 60) :
    (heckeNegative62 w f).val = hecke62 w f.val := rfl

theorem actionMatrix62_of_rows (w : {v : InfinitePlace GaussianField // IsComplex v})
    (hRows : ∀ i c, readZero (storedQuadraticRow GaussianStoredEvaluation.setup table i) c.val =
      2 * GaussianPair.action i c) :
    GaussianPair.action.map (Int.castRingHom ℂ) = evaluationMatrix
      ((GaussianStoredEvaluation.evaluate w).comp ((3 : ℂ) ^ 122 • heckeNegative62 w.val))
      (GaussianStoredEvaluation.seed w) := by
  exact storedRightCosetHecke_actionMatrix gaussianIntegerCoordinates gaussianIntegerCoordinates_conj
    3 Nat.prime_three.ne_zero w table unitaryNumerators gaussianProbeIdeal_prime
    gaussianProbe_hasWittBasis distinctCosets localHecke_exhaustive exhaustivePairing matchedConjugates
    setup terms 4 points seeds (seed w)
    (fun c => by unfold seed; apply OrbitEvaluationSetup.seedForm_standardValue)
    GaussianPair.action hRows

end Probe3

namespace Probe5

open EisensteinStoredEvaluation

def heckeNegative62 (w : InfinitePlace (Kstar 3)) :=
  storedRightCosetHeckeNegative eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
    5 Nat.prime_five.ne_zero w table unitaryNumerators (eisensteinProbeIdeal_prime 5 (.inr rfl))
    (eisensteinProbe_hasWittBasis 5 (.inr rfl)) distinctCosets localHecke_exhaustive
    exhaustivePairing matchedConjugates

theorem heckeNegative62_val (w : InfinitePlace (Kstar 3))
    (f : negativePolynomialLevelForms (Kstar 3) w 60) :
    (heckeNegative62 w f).val = hecke62 w f.val := rfl

theorem actionMatrix62_of_rows (w : {v : InfinitePlace (Kstar 3) // IsComplex v})
    (hRows : ∀ i c, readZero (storedQuadraticRow EisensteinStoredEvaluation.setup table i) c.val =
      2 * EisensteinRecovery.action5 i c) :
    EisensteinRecovery.action5.map (Int.castRingHom ℂ) = evaluationMatrix
      ((EisensteinStoredEvaluation.evaluate w).comp ((5 : ℂ) ^ 122 • heckeNegative62 w.val))
      (EisensteinStoredEvaluation.seed w) := by
  exact storedRightCosetHecke_actionMatrix eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
    5 Nat.prime_five.ne_zero w table unitaryNumerators (eisensteinProbeIdeal_prime 5 (.inr rfl))
    (eisensteinProbe_hasWittBasis 5 (.inr rfl)) distinctCosets localHecke_exhaustive
    exhaustivePairing matchedConjugates setup terms 6 points seeds (seed w)
    (fun c => by unfold seed; apply OrbitEvaluationSetup.seedForm_standardValue)
    EisensteinRecovery.action5 hRows

end Probe5

#print axioms storedRightCosetHecke_actionMatrix
#print axioms Probe2.heckeNegative62_val
#print axioms Probe2.actionMatrix62_of_rows
#print axioms Probe3.heckeNegative62_val
#print axioms Probe3.actionMatrix62_of_rows
#print axioms Probe5.heckeNegative62_val
#print axioms Probe5.actionMatrix62_of_rows

end

end K124.UnitaryNeighbors
