import UnitaryWittNumeratorHeight
import UnitaryProbeFirstColumn

/-! The normalized spherical sum on the actual completed stored representatives. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField IsDedekindDomain HeightOneSpectrum Formalism.UG GlobalTheory.SatakeWeyl
open UpperTheory.V UpperTheory.V.Af.Bc
open scoped Matrix BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000

open private completedCoordinates completedCoordinates_conj from UnitaryProbeReferenceLifts
open private mapMatrix_smul from UnitaryNeighborRealization
open private padicIntInverseOfNotDvd from RankThreeRamifiedLatticeBasis

private theorem eisensteinProbe_traceOne (q : ℕ) (hq : q = 2 ∨ q = 5) :
    let v := eisensteinProbePlace q hq
    let h := eisensteinProbePlace_conjugation q hq
    let σ := integralConjugation (cmConjAtFixedCompletion v h) (valued_cmConjAtFixedCompletion v h)
    ∃ c : intL (v.adicCompletion (Kstar 3)), σ c + c = 1 := by
  let v := eisensteinProbePlace q hq
  let h := eisensteinProbePlace_conjugation q hq
  let σ := integralConjugation (cmConjAtFixedCompletion v h) (valued_cmConjAtFixedCompletion v h)
  let β : Coeff (-1) →+* intL (v.adicCompletion (Kstar 3)) :=
    completedCoordinates v eisensteinIntegerCoordinates
  let a : Coeff (-1) := -QuadraticAlgebra.omega
  change ∃ c : intL (v.adicCompletion (Kstar 3)), σ c + c = 1
  refine ⟨β a, ?_⟩
  have hσ : σ (β a) = β (star a) :=
    completedCoordinates_conj v h eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj a
  rw [hσ, ← map_add, ← map_one β]
  exact congrArg β (by decide : star a + a = 1)

private theorem gaussianProbe_traceOne :
    let v := gaussianProbePlace
    let h := gaussianProbePlace_conjugation
    let σ := integralConjugation (cmConjAtFixedCompletion v h) (valued_cmConjAtFixedCompletion v h)
    ∃ c : intL (v.adicCompletion GaussianField), σ c + c = 1 := by
  let v := gaussianProbePlace
  let h := gaussianProbePlace_conjugation
  let p : Nat.Primes := ⟨3, Nat.prime_three⟩
  letI : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩
  letI : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) :=
    principalProbePlace_liesOver (K := GaussianField) 3 Nat.prime_three gaussianProbeIdeal_prime
  let σ := integralConjugation (cmConjAtFixedCompletion v h) (valued_cmConjAtFixedCompletion v h)
  let j := padicBaseIntegersAtPlace v p
  obtain ⟨d, hd⟩ := padicIntInverseOfNotDvd (p := 3) 2 (by decide)
  change ∃ c : intL (v.adicCompletion GaussianField), σ c + c = 1
  refine ⟨j d, ?_⟩
  have hFix : σ (j d) = j d := Subtype.ext (cmConjAtFixedCompletion_fixesPadicIntegers v h p d)
  rw [hFix, ← map_add, ← two_mul]
  simpa only [Int.cast_ofNat, map_one] using congrArg j hd

section ActualProbe

variable {K : Type} [Field K] [NumberField K] [IsCMField K]
variable {b : ℤ} {n m : ℕ}
variable (q : ℕ) (hq : q ≠ 0) (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime)

local notation "v" => principalProbePlace K q hq hp
local notation "hFix" => principalProbePlace_conjugation q hq hp
local notation "Lq" => HeightOneSpectrum.adicCompletion K v
local notation "Oq" => intL Lq
local notation "σ" => cmConjAtFixedCompletion v hFix
local notation "hσv" => valued_cmConjAtFixedCompletion v hFix

/-- A compatible Witt frame realizes the usual normalized spherical
polynomial on the stored local inverse representatives. -/
def HasStoredLocalSphericalFormula (e : Coeff b ≃+* 𝓞 K)
    (he : ∀ a, coefficientEmbedding e (star a) = IsCMField.complexConj K (coefficientEmbedding e a))
    (T : NeighborTable b n m) (hT : T.hasScaledUnitaryNumerators q) : Prop :=
    ∃ (B : GL (Fin 3) Oq) (hB : cT (integralConjugation σ hσv) B.val * B.val = -antiHermitianGram3 Oq),
      ∀ (α : Fin 1 → ℂ) (φ : GU σ 3 → ℂ), IsSphericalU q α φ → φ 1 = 1 →
        (∑ i : Fin n, φ ((standardUnitaryWittEquiv3 σ hσv B hB).symm
          (probeLocalInverseRepresentative q hq hp e he (T.numerator i) (hT i)))) =
          (q : ℂ)^2 * (α 0 + (α 0)⁻¹) + (q - 1 : ℂ)

/-- The finite sum on the actual stored local inverse representatives has
the expected unnormalized distance-two eigenvalue in a compatible Witt frame. -/
theorem storedLocalSphericalFormula (e : Coeff b ≃+* 𝓞 K)
    (he : ∀ a, coefficientEmbedding e (star a) = IsCMField.complexConj K (coefficientEmbedding e a))
    (T : NeighborTable b n m) (hT : T.hasScaledUnitaryNumerators q) (u₀ : Coeff b)
    (hLift : HasProbeReferenceLift v hFix e q u₀)
    (hTrace : ∃ c : Oq, integralConjugation σ hσv c + c = 1)
    (hMinus : storedProbeHeightCount q T u₀ .minusOne = 1)
    (hZero : storedProbeHeightCount q T u₀ .zero = q-1)
    (hPlus : storedProbeHeightCount q T u₀ .plusOne = q^4) :
    HasStoredLocalSphericalFormula q hq hp e he T hT := by
  classical
  obtain ⟨u₁, hNorm, hCong⟩ := hLift
  let u : Oq := u₁
  obtain ⟨c, hc⟩ := hTrace
  let x : Fin 3 → Oq := ![1, u, 0]
  obtain ⟨B, hB, hColumn⟩ := wittBasisWithReferenceColumn (integralConjugation σ hσv) u c hNorm hc
  refine ⟨B, hB, fun α φ hφ hone => ?_⟩
  let equiv := (standardUnitaryWittEquiv3 σ hσv B hB).symm
  let g (i : Fin n) := (probeLocalInverseRepresentative q hq hp e he (T.numerator i) (hT i))⁻¹
  let β : Coeff b →+* Oq := completedCoordinates v e
  let height (i : Fin n) := numeratorProbeHeight q (T.numerator i) u₀
  have hVal : Valued.v (q : Lq) = WithZero.exp (-1 : ℤ) := probePrime_valuation q hq hp
  have hNonzero : (q : Oq) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hNonunit : ¬ IsUnit (q : Oq) := by
    intro hUnit
    have hOne := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 hUnit
    change Valued.v (q : Lq) = 1 at hOne
    rw [hVal, ← WithZero.exp_zero] at hOne
    exact (by decide : (-1 : ℤ) ≠ 0) (WithZero.exp_inj.mp hOne)
  have hHeights (i : Fin n) : ∃ (b : upperTriangularUnitary σ 3) (k : GU σ 3), k ∈ KU σ 3 ∧
      (equiv (g i))⁻¹ = b.val * k ∧ Valued.v (mat b.val 0 0) = WithZero.exp (-(height i).exponent) := by
    let M := T.numerator i
    let N := β.mapMatrix M
    let N' := β.mapMatrix (adjoint M)
    have hMul : N' * N = (q : Oq)^2 • (1 : Matrix (Fin 3) (Fin 3) Oq) := by
      have hh := congrArg β.mapMatrix (hT i).2.1
      simpa only [map_mul, mapMatrix_smul, map_pow, map_natCast, map_one] using hh
    have hEntry (j k : Fin 3) : (q : Lq) * (g i).val.val j k = (N j k : Lq) := by
      let gR := rationalRepresentative (coefficientEmbedding e) he q hq M (hT i)
      let jK := algebraMap K Lq
      change (q : Lq) * (((bc jK (gR⁻¹).val)⁻¹).val j k) = _
      change (q : Lq) * (((bc jK gR.val) : GL (Fin 3) Lq).val j k) = _
      change (q : Lq) * jK ((q : K)⁻¹ * algebraMap (𝓞 K) K (e (M j k))) = _
      rw [map_mul, map_inv₀, map_natCast, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq), one_mul]
      exact (IsScalarTower.algebraMap_apply (𝓞 K) K Lq (e (M j k))).symm
    have hCut := wittBorelHeight_of_numerator (cmConjAtFixedCompletion_involutive v hFix) hσv
      B hB x hColumn (g i) (q : Oq) hVal N hEntry
      (primitive_image_not_divisible_cube (q : Oq) hNonzero hNonunit N N' hMul x rfl)
    have hImage : N *ᵥ x = fun j => β (M j 0) + β (M j 1) * u := by
      ext j
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, N, x]
    have hMatch := numeratorProbeHeight_in_completion e q hq hp M u₀ u₁ hCong
    change height i = completedProbeHeight (q : Oq) (fun j => β (M j 0) + β (M j 1) * u) at hMatch
    simpa only [hImage, ← hMatch, equiv] using hCut
  have hh := sphericalSum_of_probeHeightCounts q (Nat.pos_of_ne_zero hq)
    (Nat.cast_ne_zero.mpr hq) α φ hφ hone (fun i => equiv (g i)) height hHeights hMinus hZero hPlus
  simpa only [equiv, g, ← map_inv, inv_inv] using hh

end ActualProbe

theorem Probe2.storedLocalSpherical :
    HasStoredLocalSphericalFormula 2 (by decide) (eisensteinProbeIdeal_prime 2 (Or.inl rfl))
      eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj Probe2.table Probe2.unitaryNumerators := by
  obtain ⟨_, hMinus, hZero, hPlus⟩ := Probe2.storedHeightCounts
  exact storedLocalSphericalFormula 2 (by decide) (eisensteinProbeIdeal_prime 2 (Or.inl rfl))
    eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj Probe2.table Probe2.unitaryNumerators ⟨1, 2⟩
    (by simpa only [eisensteinProbePlace, if_true, if_pos (rfl : (2 : ℕ) = 2)]
      using eisensteinProbe_hasReferenceLift 2 (Or.inl rfl))
    (eisensteinProbe_traceOne 2 (Or.inl rfl)) hMinus hZero hPlus

theorem Probe3.storedLocalSpherical :
    HasStoredLocalSphericalFormula 3 (by decide) gaussianProbeIdeal_prime
      gaussianIntegerCoordinates gaussianIntegerCoordinates_conj Probe3.table Probe3.unitaryNumerators := by
  obtain ⟨_, hMinus, hZero, hPlus⟩ := Probe3.storedHeightCounts
  exact storedLocalSphericalFormula 3 (by decide) gaussianProbeIdeal_prime
    gaussianIntegerCoordinates gaussianIntegerCoordinates_conj Probe3.table Probe3.unitaryNumerators ⟨1, 4⟩
    gaussianProbe_hasReferenceLift gaussianProbe_traceOne hMinus hZero hPlus

theorem Probe5.storedLocalSpherical :
    HasStoredLocalSphericalFormula 5 (by decide) (eisensteinProbeIdeal_prime 5 (Or.inr rfl))
      eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj Probe5.table Probe5.unitaryNumerators := by
  obtain ⟨_, hMinus, hZero, hPlus⟩ := Probe5.storedHeightCounts
  exact storedLocalSphericalFormula 5 (by decide) (eisensteinProbeIdeal_prime 5 (Or.inr rfl))
    eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj Probe5.table Probe5.unitaryNumerators ⟨0, 7⟩
    (by simpa only [eisensteinProbePlace, if_neg (by decide : ¬ (5 : ℕ) = 2)]
      using eisensteinProbe_hasReferenceLift 5 (Or.inr rfl))
    (eisensteinProbe_traceOne 5 (Or.inr rfl)) hMinus hZero hPlus

#print axioms storedLocalSphericalFormula
#print axioms Probe2.storedLocalSpherical
#print axioms Probe3.storedLocalSpherical
#print axioms Probe5.storedLocalSpherical

end

end K124.UnitaryNeighbors
