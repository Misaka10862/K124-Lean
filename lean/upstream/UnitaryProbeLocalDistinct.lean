import UnitaryProbeDoubleCosets
import UnitaryNeighborAwayFromProbe
import UnitaryHeckeCosetCoverage

/-! Distinctness of the saved right cosets in each completed probe group.
Equality at the probe would imply equality at the full adelic level because
both representatives are integral at every other finite place. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField IsDedekindDomain HeightOneSpectrum Formalism.UG
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af.Bc
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {b : ℤ} {K : Type} [Field K] [NumberField K] [IsCMField K]

private def completedFiniteUnitaryMatrix (w : HeightOneSpectrum (𝓞 K)) :
    finU K 3 →* GL (Fin 3) (w.adicCompletion K) :=
  (Units.map (finiteAdeleMatrixAt K (Fin 3) w).toMonoidHom).comp (finiteUnitaryMatrix K 3)

variable (q : ℕ) (hq : q ≠ 0) (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime)

local notation "v" => principalProbePlace K q hq hp
local notation "hv" => principalProbePlace_conjugation q hq hp
local notation "σ" => cmConjAtFixedCompletion v hv

variable {n m : ℕ} (T : NeighborTable b n m)
variable (e : Coeff b ≃+* 𝓞 K)
variable (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
variable (hT : T.hasScaledUnitaryNumerators q)

theorem probeLocalCosets_injective (hDistinct : T.noDuplicateCosets q) :
    Function.Injective (fun i : Fin n =>
      (probeLocalInverseRepresentative q hq hp e he (T.numerator i) (hT i) :
        StandardUnitaryThree σ ⧸ standardCompletionLevel3 σ)) := by
  let a (i : Fin n) := adelicInverseRepresentative e he q hq (T.numerator i) (hT i)
  let l (i : Fin n) := probeLocalInverseRepresentative q hq hp e he (T.numerator i) (hT i)
  have hProbe (i : Fin n) : completedFiniteUnitaryMatrix v (a i) = (l i).val := by
    apply Units.ext
    exact (rationalUnitaryAtProbe_matches_finiteAdeles v hv
      ((rationalRepresentative (coefficientEmbedding e) he q hq (T.numerator i) (hT i))⁻¹)).symm
  have hAway (w : HeightOneSpectrum (𝓞 K))
      (hw : w ≠ v) (i : Fin n) :
      ∃ u : GL (Fin 3) (w.adicCompletionIntegers K),
        bc (w.adicCompletionIntegers K).subtype u = completedFiniteUnitaryMatrix w (a i) := by
    have hw' : (q : 𝓞 K) ∉ w.asIdeal := fun h =>
      hw ((q_mem_asIdeal_iff_principalProbePlace K q hq hp w).1 h)
    obtain ⟨u, hu⟩ := inverseRepresentative_integralAway e he q hq (T.numerator i) (hT i) w hw'
    exact ⟨u, Units.ext hu⟩
  intro i j hij
  have hL : (l i)⁻¹ * l j ∈ standardCompletionLevel3 σ := QuotientGroup.eq.mp hij
  change ((l i)⁻¹ * l j).val ∈ (bc (n := Fin 3)
    (HeightOneSpectrum.adicCompletionIntegers K v).subtype).range at hL
  have hA : (a i)⁻¹ * a j ∈ finiteUnitaryStandardLevel K 3 := by
    apply (finiteUnitaryStandardLevel_mem_iff K 3 _).2
    intro w
    suffices ∃ u : GL (Fin 3) (w.adicCompletionIntegers K),
        bc (w.adicCompletionIntegers K).subtype u = completedFiniteUnitaryMatrix w ((a i)⁻¹ * a j) by
      obtain ⟨u, hu⟩ := this
      exact ⟨u, congrArg Units.val hu⟩
    by_cases hw : w = v
    · subst w
      obtain ⟨u, hu⟩ := hL
      refine ⟨u, ?_⟩
      rw [map_mul, map_inv, hProbe, hProbe]
      exact hu
    · obtain ⟨u, hu⟩ := hAway w hw i
      obtain ⟨s, hs⟩ := hAway w hw j
      exact ⟨u⁻¹ * s, by rw [map_mul, map_inv, hu, hs, map_mul, map_inv]⟩
  exact adelicCosets_injective T e he q hq hT hDistinct (QuotientGroup.eq.mpr hA)

local notation "Kp" => standardCompletionLevel3 σ

/-- The indexed data give an embedding into the actual local double coset
quotient. -/
def storedLocalHeckeEmbedding (hBasis : HasIntegralWittBasisAt v hv) (hDistinct : T.noDuplicateCosets q) :
    Fin n ↪ HeckeCosets Kp (probeLocalStep q hq hp hBasis) where
  toFun i :=
    let r := probeLocalInverseRepresentative q hq hp e he (T.numerator i) (hT i)
    ⟨r, ⟨r, inverseRepresentative_mem_probeLocalDoubleCoset q hq hp hBasis
      e he (T.numerator i) (hT i), rfl⟩⟩
  inj' := fun _ _ h => probeLocalCosets_injective q hq hp T e he hT hDistinct
    (congrArg Subtype.val h)

namespace Probe2

def localHeckeEmbedding :
    let hp := eisensteinProbeIdeal_prime 2 (.inl rfl)
    let w := principalProbePlace (Kstar 3) 2 Nat.prime_two.ne_zero hp
    let s := cmConjAtFixedCompletion w (principalProbePlace_conjugation 2 Nat.prime_two.ne_zero hp)
    Fin 18 ↪ HeckeCosets (standardCompletionLevel3 s)
      (probeLocalStep 2 Nat.prime_two.ne_zero hp (eisensteinProbe_hasWittBasis 2 (.inl rfl))) :=
  storedLocalHeckeEmbedding 2 Nat.prime_two.ne_zero (eisensteinProbeIdeal_prime 2 (.inl rfl))
    table eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj unitaryNumerators
    (eisensteinProbe_hasWittBasis 2 (.inl rfl)) distinctCosets

end Probe2

namespace Probe3

def localHeckeEmbedding :
    let w := principalProbePlace GaussianField 3 Nat.prime_three.ne_zero gaussianProbeIdeal_prime
    let s := cmConjAtFixedCompletion w
      (principalProbePlace_conjugation 3 Nat.prime_three.ne_zero gaussianProbeIdeal_prime)
    Fin 84 ↪ HeckeCosets (standardCompletionLevel3 s)
      (probeLocalStep 3 Nat.prime_three.ne_zero gaussianProbeIdeal_prime gaussianProbe_hasWittBasis) :=
  storedLocalHeckeEmbedding 3 Nat.prime_three.ne_zero gaussianProbeIdeal_prime
    table gaussianIntegerCoordinates gaussianIntegerCoordinates_conj unitaryNumerators
    gaussianProbe_hasWittBasis distinctCosets

end Probe3

namespace Probe5

def localHeckeEmbedding :
    let hp := eisensteinProbeIdeal_prime 5 (.inr rfl)
    let w := principalProbePlace (Kstar 3) 5 Nat.prime_five.ne_zero hp
    let s := cmConjAtFixedCompletion w (principalProbePlace_conjugation 5 Nat.prime_five.ne_zero hp)
    Fin 630 ↪ HeckeCosets (standardCompletionLevel3 s)
      (probeLocalStep 5 Nat.prime_five.ne_zero hp (eisensteinProbe_hasWittBasis 5 (.inr rfl))) :=
  storedLocalHeckeEmbedding 5 Nat.prime_five.ne_zero (eisensteinProbeIdeal_prime 5 (.inr rfl))
    table eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj unitaryNumerators
    (eisensteinProbe_hasWittBasis 5 (.inr rfl)) distinctCosets

end Probe5

#print axioms probeLocalCosets_injective
#print axioms storedLocalHeckeEmbedding
#print axioms Probe2.localHeckeEmbedding
#print axioms Probe3.localHeckeEmbedding
#print axioms Probe5.localHeckeEmbedding

end

end K124.UnitaryNeighbors
