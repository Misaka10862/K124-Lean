import UnitaryNormalizedPrincipalSeries
import UnitarySphericalHeckeTranslations

/-! The stored Hecke operators act on the actual smooth spherical vectors. -/

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain HeightOneSpectrum Matrix Formalism.UG
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SatakeWeyl GlobalTheory.UnitaryBC
open UpperTheory.V UpperTheory.V.Af.Bc
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

variable {K : Type} [Field K] [NumberField K] [IsCMField K]
variable (q : ℕ) (hq : q ≠ 0) (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime)
variable {b : ℤ} {n m : ℕ}
variable (T : NeighborTable b n m) (e : Coeff b ≃+* 𝓞 K)
variable (he : ∀ a, coefficientEmbedding e (star a) = IsCMField.complexConj K (coefficientEmbedding e a))
variable (hT : T.hasScaledUnitaryNumerators q)

local notation "v" => principalProbePlace K q hq hp
local notation "hv" => principalProbePlace_conjugation q hq hp
local notation "Lq" => HeightOneSpectrum.adicCompletion K v
local notation "σq" => cmConjAtFixedCompletion v hv
local notation "hσq" => valued_cmConjAtFixedCompletion v hv

/-- At the probe, the projections of the stored adelic representatives
define a finite Hecke sum with an eigenvector in the smooth principal series. -/
def HasStoredPrincipalSeriesHeckeEigenvector : Prop :=
  ∃ (B : GL (Fin 3) (intL Lq))
    (hB : cT (integralConjugation σq hσq) B.val * B.val = -antiHermitianGram3 (intL Lq)),
    let frame := (standardUnitaryWittEquiv3 σq hσq B hB).symm
    let r := fun i : Fin n ↦ frame (finiteUnitaryAtFixedProbe v hv
      (adelicInverseRepresentative e he q hq (T.numerator i) (hT i)))
    let P := upperTriangularUnitary σq 3
    ∀ z : ℂˣ,
      let π := ofChar ((normalizedFirstDiagonalCharacter q hq z).comp
        (unitaryBorelDiagonal (σ := σq) (n := 3) 0))
      ∃ f : indSpace P π, f ∈ smoothPart (ind P π) ∧ (f : GU σq 3 → ℂ) 1 = 1 ∧
        (∑ i, ind P π (r i) f) =
          ((q : ℂ)^2 * ((z : ℂ) + (z : ℂ)⁻¹) + (q - 1 : ℂ)) • f

variable (hBasis : HasIntegralWittBasisAt (principalProbePlace K q hq hp)
  (principalProbePlace_conjugation q hq hp)) (hDistinct : T.noDuplicateCosets q)
variable (hComplete : Function.Surjective (storedLocalHeckeEmbedding q hq hp T e he hT hBasis hDistinct))

include hBasis hDistinct hComplete in
theorem storedPrincipalSeriesHeckeEigenvector
    (hSphere : HasStoredLocalSphericalFormula q hq hp e he T hT) :
    HasStoredPrincipalSeriesHeckeEigenvector q hq hp T e he hT := by
  obtain ⟨B, hB, hTranslation⟩ :=
    storedSphericalRightTranslationEigen q hq hp T e he hT hBasis hDistinct hComplete hSphere
  refine ⟨B, hB, ?_⟩
  intro frame r P z π
  obtain ⟨f, hSmooth, hOne, hSpherical⟩ := normalizedPrincipalSeries_spherical σq hσq q hq z
  refine ⟨f, hSmooth, hOne, ?_⟩
  apply Subtype.ext
  funext g
  let eval : indSpace P π →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ (φ : GU σq 3 → ℂ) g
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eigenvalue : ℂ := (q : ℂ)^2 * ((z : ℂ) + (z : ℂ)⁻¹) + (q - 1 : ℂ)
  change eval (∑ i, ind P π (r i) f) = eval (eigenvalue • f)
  rw [map_sum, map_smul]
  change (∑ i, (f : GU σq 3 → ℂ) (g * r i)) = eigenvalue * (f : GU σq 3 → ℂ) g
  simp_rw [r, storedAdelicRepresentative_atProbe q hq hp T e he hT]
  exact hTranslation (fun _ ↦ (z : ℂ)) (f : GU σq 3 → ℂ) hSpherical hOne g

namespace Probe2

theorem storedPrincipalSeriesHecke :
    HasStoredPrincipalSeriesHeckeEigenvector 2 Nat.prime_two.ne_zero
      (eisensteinProbeIdeal_prime 2 (.inl rfl)) table eisensteinIntegerCoordinates
      eisensteinIntegerCoordinates_conj unitaryNumerators :=
  storedPrincipalSeriesHeckeEigenvector 2 Nat.prime_two.ne_zero (eisensteinProbeIdeal_prime 2 (.inl rfl))
    table eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj unitaryNumerators
    (eisensteinProbe_hasWittBasis 2 (.inl rfl)) distinctCosets localHecke_exhaustive storedLocalSpherical

end Probe2

namespace Probe3

theorem storedPrincipalSeriesHecke :
    HasStoredPrincipalSeriesHeckeEigenvector 3 Nat.prime_three.ne_zero
      gaussianProbeIdeal_prime table gaussianIntegerCoordinates
      gaussianIntegerCoordinates_conj unitaryNumerators :=
  storedPrincipalSeriesHeckeEigenvector 3 Nat.prime_three.ne_zero gaussianProbeIdeal_prime
    table gaussianIntegerCoordinates gaussianIntegerCoordinates_conj unitaryNumerators
    gaussianProbe_hasWittBasis distinctCosets localHecke_exhaustive storedLocalSpherical

end Probe3

namespace Probe5

theorem storedPrincipalSeriesHecke :
    HasStoredPrincipalSeriesHeckeEigenvector 5 Nat.prime_five.ne_zero
      (eisensteinProbeIdeal_prime 5 (.inr rfl)) table eisensteinIntegerCoordinates
      eisensteinIntegerCoordinates_conj unitaryNumerators :=
  storedPrincipalSeriesHeckeEigenvector 5 Nat.prime_five.ne_zero (eisensteinProbeIdeal_prime 5 (.inr rfl))
    table eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj unitaryNumerators
    (eisensteinProbe_hasWittBasis 5 (.inr rfl)) distinctCosets localHecke_exhaustive storedLocalSpherical

end Probe5

#print axioms storedPrincipalSeriesHeckeEigenvector
#print axioms Probe2.storedPrincipalSeriesHecke
#print axioms Probe3.storedPrincipalSeriesHecke
#print axioms Probe5.storedPrincipalSeriesHecke

end

end K124.UnitaryNeighbors
