import UnitaryProbeLocalExhaustion
import UnitaryStoredAdelicHecke
import UnitaryStoredHeckeTrace

/-! The three actual finite adelic Hecke operators in bidegree (61,61). -/

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain InfinitePlace Formalism.UG UnitaryPolynomial
open GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af.Bc
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] [NumberField K] [IsCMField K]
variable (q : ℕ) (hq : q ≠ 0) (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime)
variable {b : ℤ} {n m : ℕ} (T : NeighborTable b n m)
variable (e : Coeff b ≃+* 𝓞 K)
variable (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
variable (hT : T.hasScaledUnitaryNumerators q)

local notation "S" => finiteUnitaryStandardLevel K 3

variable (hBasis : HasIntegralWittBasisAt (principalProbePlace K q hq hp)
  (principalProbePlace_conjugation q hq hp))
variable (hDistinct : T.noDuplicateCosets q)
variable (hComplete : Function.Surjective (storedLocalHeckeEmbedding q hq hp T e he hT hBasis hDistinct))
variable (w : InfinitePlace K)

local notation "ρ" => unitaryFullQuotientRepresentation K w 60
local notation "F" => eqvM finPtHom ρ S

/-- Sum over the checked inverse representatives of the actual double coset. -/
def storedRightCosetHecke : F →ₗ[ℂ] F :=
  let h := storedAdelicHeckeReindex q hq hp T e he hT hBasis hDistinct hComplete
  rightCosetHecke finPtHom ρ S
    (fun i : Fin n => adelicInverseRepresentative e he q hq (T.numerator i) (hT i))
    h.choose h.choose_spec.choose h.choose_spec.choose_spec

theorem storedRightCosetHecke_scaled_value (f : F) (z : ContractionPoint) :
    (q : ℂ) ^ 122 * evaluateContractionQuotient 60 z
      ((storedRightCosetHecke q hq hp T e he hT hBasis hDistinct hComplete w f).val 1) =
      ∑ i, numeratorValue e he q hq w f z (T.numerator i) (hT i) := by
  unfold storedRightCosetHecke
  exact evaluate_storedRightCosetHecke e he q hq w T hT f z _ _ _

theorem storedRightCosetHecke_scaled_paired_sum (f : F) (z : ContractionPoint)
    (hx : ∀ i, star (z.x i) = z.x i) (hy : ∀ i, star (z.y i) = z.y i)
    (p : fullBidegree ℂ 61) (hpReal : MvPolynomial.map (starRingEnd ℂ) p.val = p.val)
    (hLift : contractionProjection ℂ 1 60 p = f.val 1)
    (hEnum : T.pairingEnumerates) (hPair : T.conjugationMatches q) :
    let value := fun i : Fin n => numeratorValue e he q hq w f z (T.numerator i) (hT i)
    (2 : ℕ) • ((q : ℂ) ^ 122 * evaluateContractionQuotient 60 z
      ((storedRightCosetHecke q hq hp T e he hT hBasis hDistinct hComplete w f).val 1)) =
      ∑ j, (T.pairs j).weight • (value (T.pairs j).first + star (value (T.pairs j).first)) := by
  intro value
  have hscaled := storedRightCosetHecke_scaled_value q hq hp T e he hT hBasis hDistinct hComplete w f z
  exact (congrArg (fun a : ℂ => (2 : ℕ) • a) hscaled).trans
    (numeratorValues_paired_sum e he q hq w T hT f z hx hy p hpReal hLift hEnum hPair)

namespace Probe2

def hecke62 (w : InfinitePlace (Kstar 3)) :=
  storedRightCosetHecke 2 Nat.prime_two.ne_zero (eisensteinProbeIdeal_prime 2 (.inl rfl))
    table eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj unitaryNumerators
    (eisensteinProbe_hasWittBasis 2 (.inl rfl)) distinctCosets localHecke_exhaustive w

end Probe2

namespace Probe3

def hecke62 (w : InfinitePlace GaussianField) :=
  storedRightCosetHecke 3 Nat.prime_three.ne_zero gaussianProbeIdeal_prime
    table gaussianIntegerCoordinates gaussianIntegerCoordinates_conj unitaryNumerators
    gaussianProbe_hasWittBasis distinctCosets localHecke_exhaustive w

end Probe3

namespace Probe5

def hecke62 (w : InfinitePlace (Kstar 3)) :=
  storedRightCosetHecke 5 Nat.prime_five.ne_zero (eisensteinProbeIdeal_prime 5 (.inr rfl))
    table eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj unitaryNumerators
    (eisensteinProbe_hasWittBasis 5 (.inr rfl)) distinctCosets localHecke_exhaustive w

end Probe5

#print axioms storedRightCosetHecke_scaled_paired_sum
#print axioms Probe2.hecke62
#print axioms Probe3.hecke62
#print axioms Probe5.hecke62

end

end K124.UnitaryNeighbors
