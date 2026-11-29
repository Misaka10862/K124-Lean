import UnitaryWittNeighborFactorization
import UnitaryInertProbeCompletions
import UnitaryNeighborProbeValuation

/-! Transport the Witt double coset to the standard Hermitian lattice and
identify the completed local double coset of the saved representatives. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField IsDedekindDomain HeightOneSpectrum Formalism.UG
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af.Bc
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

section LocalTransport

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

abbrev StandardUnitaryThree (σ : L →+* L) := UJ σ (1 : Matrix (Fin 3) (Fin 3) L)

/-- The full stabilizer of the standard integral lattice in the completed
unitary group. -/
def standardCompletionLevel3 (σ : L →+* L) : Subgroup (StandardUnitaryThree σ) :=
  (bc (n := Fin 3) (intL L).subtype).range.comap (StandardUnitaryThree σ).subtype

theorem standardCompletionLevel3_mem_iff {σ : L →+* L}
    (hσv : ∀ x, Valued.v (σ x) = Valued.v x) (g : StandardUnitaryThree σ) :
    g ∈ standardCompletionLevel3 σ ↔ ∀ i j, g.val.val i j ∈ intL L := by
  let ρ := (intL L).subtype
  change g.val ∈ (bc (n := Fin 3) ρ).range ↔ _
  constructor
  · rintro ⟨a, ha⟩ i j
    have hA : ρ.mapMatrix a.val = g.val.val := congrArg Units.val ha
    rw [← hA]
    exact (a.val i j).property
  · intro h
    let A : Matrix (Fin 3) (Fin 3) (intL L) := Matrix.of fun i j => ⟨g.val.val i j, h i j⟩
    let B := cT (integralConjugation σ hσv) A
    have hA : ρ.mapMatrix A = g.val.val := rfl
    have hB : ρ.mapMatrix B = cT σ (ρ.mapMatrix A) := rfl
    have hInj : Function.Injective (ρ.mapMatrix : Matrix (Fin 3) (Fin 3) (intL L) →+* _) := by
      intro X Y hXY
      exact Matrix.ext (fun i j => Subtype.ext (congrFun (congrFun hXY i) j))
    have hBA : B * A = 1 := by
      apply hInj
      rw [map_mul, hB, hA, map_one]
      have hg : cT σ g.val.val * (1 : Matrix (Fin 3) (Fin 3) L) * g.val.val = 1 := g.property
      simpa only [Matrix.mul_one] using hg
    exact ⟨⟨A, B, mul_eq_one_comm.mp hBA, hBA⟩, Units.ext hA⟩

private theorem integralEntries_mul {A B : Matrix (Fin 3) (Fin 3) L}
    (hA : ∀ i j, A i j ∈ intL L) (hB : ∀ i j, B i j ∈ intL L) :
    ∀ i j, (A * B) i j ∈ intL L := by
  intro i j
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => mul_mem (hA i k) (hB k j)

private theorem integralFrameEntries (T : GL (Fin 3) (intL L)) :
    ∀ i j, (bc (intL L).subtype T).val i j ∈ intL L :=
  fun i j => (T.val i j).property

private theorem integralFrameInverseEntries (T : GL (Fin 3) (intL L)) :
    ∀ i j, ((bc (intL L).subtype T)⁻¹).val i j ∈ intL L := by
  rw [← map_inv]
  exact integralFrameEntries T⁻¹

/-- The neighbor step in the original standard coordinates. -/
def standardNeighborStep3 {σ : L →+* L} (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (T : GL (Fin 3) (intL L))
    (hGram : cT (integralConjugation σ hσv) T.val * T.val = -antiHermitianGram3 (intL L))
    (π : L) (hπ0 : π ≠ 0) (hσπ : σ π = π) : StandardUnitaryThree σ :=
  standardUnitaryWittEquiv3 σ hσv T hGram (Witt.wittNeighborStep π hπ0 hσπ)

theorem mem_standardNeighborDoubleCoset3 {σ : L →+* L}
    (hσσ : ∀ x, σ (σ x) = x) (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (T : GL (Fin 3) (intL L))
    (hGram : cT (integralConjugation σ hσv) T.val * T.val = -antiHermitianGram3 (intL L))
    {π : L} (hπ0 : π ≠ 0) (hσπ : σ π = π)
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) (g : StandardUnitaryThree σ)
    (hScaled : ∀ i j, π * g.val.val i j ∈ intL L) (hNot : g ∉ standardCompletionLevel3 σ) :
    g ∈ DoubleCoset.doubleCoset (standardNeighborStep3 hσv T hGram π hπ0 hσπ)
      (standardCompletionLevel3 σ) (standardCompletionLevel3 σ) := by
  let f := standardUnitaryWittEquiv3 σ hσv T hGram
  let S := bc (intL L).subtype T
  have hS : ∀ i j, S.val i j ∈ intL L := integralFrameEntries T
  have hSi : ∀ i j, (S⁻¹).val i j ∈ intL L := integralFrameInverseEntries T
  have hForward (u : GU σ 3) (hu : u ∈ KU σ 3) : f u ∈ standardCompletionLevel3 σ := by
    apply (standardCompletionLevel3_mem_iff hσv (f u)).2
    have hu' : ∀ i j, u.val.val i j ∈ intL L := (GlobalTheory.SatakeWeyl.mem_KU_iff hσv u).1 hu
    rw [show (f u).val = S * u.val * S⁻¹ from standardUnitaryWittEquiv3_val σ hσv T hGram u]
    exact integralEntries_mul (integralEntries_mul hS hu') hSi
  let x := f.symm g
  have hScaled' : ∀ i j, π * x.val.val i j ∈ intL L := by
    have hg : ∀ i j, (π • g.val.val) i j ∈ intL L := hScaled
    intro i j
    change (π • x.val.val) i j ∈ intL L
    rw [show x.val = S⁻¹ * g.val * S from standardUnitaryWittEquiv3_symm_val σ hσv T hGram g]
    change (π • ((S⁻¹).val * g.val.val * S.val)) i j ∈ intL L
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    exact integralEntries_mul (integralEntries_mul hSi hg) hS i j
  have hXNot : x ∉ KU σ 3 := by
    intro hx
    apply hNot
    rw [← f.apply_symm_apply g]
    exact hForward x hx
  obtain ⟨a, ha, b, hb, hx⟩ := DoubleCoset.mem_doubleCoset.mp
    (Witt.mem_wittNeighborDoubleCoset hσσ hσv hπ0 hσπ hπ x hScaled' hXNot)
  refine DoubleCoset.mem_doubleCoset.mpr ⟨f a, hForward a ha, f b, hForward b hb, ?_⟩
  change g = f a * f (Witt.wittNeighborStep π hπ0 hσπ) * f b
  calc
    g = f x := (f.apply_symm_apply g).symm
    _ = _ := by rw [hx, map_mul, map_mul]

end LocalTransport

section ProbeMembership

variable {b : ℤ} {K : Type} [Field K] [NumberField K] [IsCMField K]

/-- Entrywise completion of the rational unitary point at a conjugation-fixed
place. -/
def rationalUnitaryAtProbe (v : HeightOneSpectrum (𝓞 K)) (hv : cPl v = v) (g : UE K 3) :
    StandardUnitaryThree (cmConjAtFixedCompletion v hv) := by
  let φ := algebraMap K (v.adicCompletion K)
  let σ := cmConjAtFixedCompletion v hv
  let c := (IsCMField.complexConj K).toRingHom
  refine ⟨bc φ g.val, ?_⟩
  have hg : cT c g.val.val * g.val.val = 1 := by
    have h := g.property
    change cT c g.val.val * (1 : Matrix (Fin 3) (Fin 3) K) * g.val.val = 1 at h
    simpa only [Matrix.mul_one] using h
  have hC : cT σ (φ.mapMatrix g.val.val) = φ.mapMatrix (cT c g.val.val) := by
    ext i j : 1
    exact cmConjAtFixedCompletion_above v hv (g.val.val j i)
  change cT σ (φ.mapMatrix g.val.val) * (1 : Matrix (Fin 3) (Fin 3) (v.adicCompletion K)) *
    φ.mapMatrix g.val.val = 1
  rw [Matrix.mul_one, hC, ← map_mul, hg, map_one]

theorem rationalUnitaryAtProbe_matches_finiteAdeles (v : HeightOneSpectrum (𝓞 K)) (hv : cPl v = v)
    (g : UE K 3) : (rationalUnitaryAtProbe v hv g).val.val =
      finiteAdeleMatrixAt K (Fin 3) v (finiteUnitaryMatrix K 3 (finPtHom g)).val := by
  rw [finiteUnitaryMatrix_finPtHom]
  rfl

variable (q : ℕ) (hq : q ≠ 0) (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime)

local notation "v" => principalProbePlace K q hq hp
local notation "hv" => principalProbePlace_conjugation q hq hp
local notation "σ" => cmConjAtFixedCompletion v hv
local notation "Lq" => HeightOneSpectrum.adicCompletion K v
local notation "Oq" => HeightOneSpectrum.adicCompletionIntegers K v

private theorem probePrime_nonzero : (q : Lq) ≠ 0 := by
  intro h
  apply (Nat.cast_ne_zero.mpr hq : (q : K) ≠ 0)
  apply (algebraMap K Lq).injective
  simpa only [map_natCast, map_zero] using h

/-- The standard-form step obtained from an integral Witt basis at the inert
prime generated by `q`. -/
def probeLocalStep (hBasis : HasIntegralWittBasisAt v hv) : StandardUnitaryThree σ :=
  standardNeighborStep3 (valued_cmConjAtFixedCompletion v hv) hBasis.choose hBasis.choose_spec
    (q : Lq) (probePrime_nonzero q hq hp) (map_natCast σ q)

def probeLocalDoubleCoset (hBasis : HasIntegralWittBasisAt v hv) : Set (StandardUnitaryThree σ) :=
  DoubleCoset.doubleCoset (probeLocalStep q hq hp hBasis)
    (standardCompletionLevel3 σ) (standardCompletionLevel3 σ)

def probeLocalInverseRepresentative (e : Coeff b ≃+* 𝓞 K)
    (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
    (M : Numerator b) (hM : scaledUnitary q M) : StandardUnitaryThree σ :=
  rationalUnitaryAtProbe v hv ((rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹)

theorem inverseRepresentative_mem_probeLocalDoubleCoset (hBasis : HasIntegralWittBasisAt v hv)
    (e : Coeff b ≃+* 𝓞 K)
    (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
    (M : Numerator b) (hM : scaledUnitary q M) :
    probeLocalInverseRepresentative q hq hp e he M hM ∈ probeLocalDoubleCoset q hq hp hBasis := by
  let g := rationalRepresentative (coefficientEmbedding e) he q hq M hM
  let x := probeLocalInverseRepresentative q hq hp e he M hM
  let hVal := valued_cmConjAtFixedCompletion v hv
  have hScaled (i j : Fin 3) : (q : Lq) * x.val.val i j ∈ intL Lq :=
    timesProbe_unscale_integral e q hq (adjoint M) v i j
  have hNot : x ∉ standardCompletionLevel3 σ := by
    intro hx
    apply inverseRepresentative_nonintegralAtProbe e he q hq hp M hM
    change ∀ i j, finiteAdeleMatrixAt K (Fin 3) v
      (finiteUnitaryMatrix K 3 (finPtHom g⁻¹)).val i j ∈ Oq
    rw [← rationalUnitaryAtProbe_matches_finiteAdeles v hv g⁻¹]
    exact (standardCompletionLevel3_mem_iff hVal x).1 hx
  exact mem_standardNeighborDoubleCoset3 (cmConjAtFixedCompletion_involutive v hv) hVal
    hBasis.choose hBasis.choose_spec (probePrime_nonzero q hq hp) (map_natCast σ q)
    (probePrime_valuation q hq hp) x hScaled hNot

end ProbeMembership

namespace Probe2

theorem storedNeighbor_mem_localDoubleCoset (i : Fin 18) :
    let hp := eisensteinProbeIdeal_prime 2 (.inl rfl)
    probeLocalInverseRepresentative 2 Nat.prime_two.ne_zero hp eisensteinIntegerCoordinates
      eisensteinIntegerCoordinates_conj (table.numerator i) (unitaryNumerators i) ∈
      probeLocalDoubleCoset 2 Nat.prime_two.ne_zero hp (eisensteinProbe_hasWittBasis 2 (.inl rfl)) :=
  inverseRepresentative_mem_probeLocalDoubleCoset 2 Nat.prime_two.ne_zero (eisensteinProbeIdeal_prime 2 (.inl rfl))
    (eisensteinProbe_hasWittBasis 2 (.inl rfl)) eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
    (table.numerator i) (unitaryNumerators i)

end Probe2

namespace Probe3

theorem storedNeighbor_mem_localDoubleCoset (i : Fin 84) :
    probeLocalInverseRepresentative 3 Nat.prime_three.ne_zero gaussianProbeIdeal_prime gaussianIntegerCoordinates
      gaussianIntegerCoordinates_conj (table.numerator i) (unitaryNumerators i) ∈
      probeLocalDoubleCoset 3 Nat.prime_three.ne_zero gaussianProbeIdeal_prime gaussianProbe_hasWittBasis :=
  inverseRepresentative_mem_probeLocalDoubleCoset 3 Nat.prime_three.ne_zero gaussianProbeIdeal_prime gaussianProbe_hasWittBasis
    gaussianIntegerCoordinates gaussianIntegerCoordinates_conj (table.numerator i) (unitaryNumerators i)

end Probe3

namespace Probe5

theorem storedNeighbor_mem_localDoubleCoset (i : Fin 630) :
    let hp := eisensteinProbeIdeal_prime 5 (.inr rfl)
    probeLocalInverseRepresentative 5 Nat.prime_five.ne_zero hp eisensteinIntegerCoordinates
      eisensteinIntegerCoordinates_conj (table.numerator i) (unitaryNumerators i) ∈
      probeLocalDoubleCoset 5 Nat.prime_five.ne_zero hp (eisensteinProbe_hasWittBasis 5 (.inr rfl)) :=
  inverseRepresentative_mem_probeLocalDoubleCoset 5 Nat.prime_five.ne_zero (eisensteinProbeIdeal_prime 5 (.inr rfl))
    (eisensteinProbe_hasWittBasis 5 (.inr rfl)) eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
    (table.numerator i) (unitaryNumerators i)

end Probe5

#print axioms standardCompletionLevel3_mem_iff
#print axioms mem_standardNeighborDoubleCoset3
#print axioms rationalUnitaryAtProbe_matches_finiteAdeles
#print axioms inverseRepresentative_mem_probeLocalDoubleCoset
#print axioms Probe2.storedNeighbor_mem_localDoubleCoset
#print axioms Probe3.storedNeighbor_mem_localDoubleCoset
#print axioms Probe5.storedNeighbor_mem_localDoubleCoset

end

end K124.UnitaryNeighbors
