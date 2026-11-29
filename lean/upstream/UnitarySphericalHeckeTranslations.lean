import UnitaryStoredLocalSpherical
import UnitaryHeckeProbes62

/-! The finite right-translation operator on the normalized spherical vector. -/

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain HeightOneSpectrum Matrix Formalism.UG
open GlobalTheory.SatakeWeyl GlobalTheory.UnitaryBC
open UpperTheory.V UpperTheory.V.Af.Bc
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

open private standardWitt_mem_level from UnitaryProbeLocalExhaustion

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L} {I : Type} [Fintype I]

/-- A sum over right-level cosets preserves the left Borel character and acts on
the normalized spherical line by its value at the identity. -/
theorem sphericalRightTranslationEigen (hσσ : ∀ x, σ (σ x) = x)
    (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (q : ℕ) (α : Fin 1 → ℂ) (φ : GU σ 3 → ℂ)
    (hφ : IsSphericalU q α φ) (hOne : φ 1 = 1) (r : I → GU σ 3)
    (hReindex : ∀ k ∈ KU σ 3, ∃ (p : Equiv.Perm I) (u : I → KU σ 3),
      ∀ i, k * r i = r (p i) * (u i : GU σ 3)) (g : GU σ 3) :
    (∑ i, φ (g * r i)) = (∑ i, φ (r i)) * φ g := by
  obtain ⟨b, k, hb, hk, rfl⟩ := unitaryIwasawaWithFullIntegralGroup σ hσσ hσv 3 g
  obtain ⟨p, u, hp⟩ := hReindex k hk
  have hAt (i : I) : φ ((b * k) * r i) = chiDeltaU q α b * φ (r (p i)) := by
    rw [mul_assoc, hp i, ← mul_assoc]
    exact hφ b (r (p i)) (u i : GU σ 3) hb (u i).property
  have hbk : φ (b * k) = chiDeltaU q α b := by
    simpa only [mul_one, hOne] using hφ b 1 k hb hk
  simp_rw [hAt]
  rw [← Finset.mul_sum, Equiv.sum_comp p (fun i ↦ φ (r i)), hbk]
  exact mul_comm _ _

section ActualProbe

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

/-- The component of a stored adelic representative is precisely the
representative used in the spherical computation. -/
theorem storedAdelicRepresentative_atProbe (i : Fin n) :
    finiteUnitaryAtFixedProbe v hv (adelicInverseRepresentative e he q hq (T.numerator i) (hT i)) =
      probeLocalInverseRepresentative q hq hp e he (T.numerator i) (hT i) := by
  apply Subtype.ext
  apply Units.ext
  rw [finiteUnitaryAtFixedProbe_val]
  exact (rationalUnitaryAtProbe_matches_finiteAdeles v hv
    ((rationalRepresentative (coefficientEmbedding e) he q hq (T.numerator i) (hT i))⁻¹)).symm

variable (hBasis : HasIntegralWittBasisAt (principalProbePlace K q hq hp)
  (principalProbePlace_conjugation q hq hp)) (hDistinct : T.noDuplicateCosets q)
variable (hComplete : Function.Surjective (storedLocalHeckeEmbedding q hq hp T e he hT hBasis hDistinct))

include hBasis hDistinct hComplete in
/-- The normalized spherical line is a joint source of the same right
translations used in the global Hecke operator, in a Witt frame giving the
audited probe eigenvalue. -/
theorem storedSphericalRightTranslationEigen (hSphere : HasStoredLocalSphericalFormula q hq hp e he T hT) :
    ∃ (B : GL (Fin 3) (intL Lq))
      (hB : cT (integralConjugation σq hσq) B.val * B.val = -antiHermitianGram3 (intL Lq)),
      let frame := (standardUnitaryWittEquiv3 σq hσq B hB).symm
      let r := fun i : Fin n ↦ frame (probeLocalInverseRepresentative q hq hp e he (T.numerator i) (hT i))
      ∀ (α : Fin 1 → ℂ) (φ : GU σq 3 → ℂ), IsSphericalU q α φ → φ 1 = 1 →
        ∀ g, (∑ i, φ (g * r i)) =
          ((q : ℂ)^2 * (α 0 + (α 0)⁻¹) + (q - 1 : ℂ)) * φ g := by
  obtain ⟨B, hB, hSum⟩ := hSphere
  let E := standardUnitaryWittEquiv3 σq hσq B hB
  let projection := E.symm.toMonoidHom.comp (finiteUnitaryAtFixedProbe v hv)
  let localRep (i : Fin n) := E.symm (probeLocalInverseRepresentative q hq hp e he (T.numerator i) (hT i))
  let adelicRep (i : Fin n) := adelicInverseRepresentative e he q hq (T.numerator i) (hT i)
  have hRep (i : Fin n) : projection (adelicRep i) = localRep i :=
    congrArg E.symm (storedAdelicRepresentative_atProbe q hq hp T e he hT i)
  obtain ⟨permutation, factor, hFactor⟩ := storedAdelicHeckeReindex q hq hp T e he hT hBasis hDistinct hComplete
  have hInLevel (k : finiteUnitaryStandardLevel K 3) : projection k.val ∈ KU σq 3 := by
    apply (standardWitt_mem_level hσq B hB (projection k.val)).mp
    change E (E.symm (finiteUnitaryAtFixedProbe v hv k.val)) ∈ standardCompletionLevel3 σq
    rw [E.apply_symm_apply]
    exact finiteUnitaryAtFixedProbe_mem_level v hv k.property
  have hLocal (k : GU σq 3) (hk : k ∈ KU σq 3) :
      ∃ (p : Equiv.Perm (Fin n)) (u : Fin n → KU σq 3),
        ∀ i, k * localRep i = localRep (p i) * (u i : GU σq 3) := by
    obtain ⟨l, hl, hlk⟩ := finiteUnitaryIntegralAtFixedProbe_lift v hv (E k)
      ((standardWitt_mem_level hσq B hB k).mpr hk)
    let l' : finiteUnitaryStandardLevel K 3 := ⟨l, hl⟩
    refine ⟨permutation l', fun i => ⟨projection (factor l' i).val, hInLevel (factor l' i)⟩, ?_⟩
    intro i
    have hl' : projection l = k := (congrArg E.symm hlk).trans (E.symm_apply_apply k)
    have hh := congrArg projection (hFactor l' i)
    change projection (l * adelicRep i) =
      projection (adelicRep (permutation l' i) * (factor l' i).val) at hh
    simpa only [map_mul, hl', hRep] using hh
  refine ⟨B, hB, fun α φ hφ hOne g => ?_⟩
  change (∑ i, φ (g * localRep i)) = _
  rw [sphericalRightTranslationEigen (cmConjAtFixedCompletion_involutive v hv) hσq
    q α φ hφ hOne localRep hLocal g, hSum α φ hφ hOne]

end ActualProbe

#print axioms sphericalRightTranslationEigen
#print axioms storedAdelicRepresentative_atProbe
#print axioms storedSphericalRightTranslationEigen

end

end K124.UnitaryNeighbors
