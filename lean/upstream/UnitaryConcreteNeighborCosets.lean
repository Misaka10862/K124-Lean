import UnitaryNeighborIntegerCoordinates
import UnitaryStoredNeighbors2
import UnitaryStoredNeighbors3
import UnitaryStoredNeighbors5

/-! The three checked numerator tables give distinct cosets for the actual
standard levels of the auxiliary fields. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {b : ℤ}

private theorem conjugate_mul (M N : Numerator b) :
    conjugate (M * N) = conjugate M * conjugate N :=
  ((starRingEnd (Coeff b)).mapMatrix).map_mul M N

private theorem conjugate_adjoint (M : Numerator b) :
    conjugate (adjoint M) = adjoint (conjugate M) := rfl

private theorem conjugate_scaled_identity (q : ℕ) :
    conjugate (((q : Coeff b) ^ 2) • (1 : Numerator b)) =
      ((q : Coeff b) ^ 2) • (1 : Numerator b) := by
  ext i j : 1
  change star ((q : Coeff b) ^ 2 * (1 : Numerator b) i j) = _
  by_cases h : i = j <;> simp [Matrix.one_apply, h, star_natCast, star_pow]

theorem scaledUnitary_conjugate {q : ℕ} {M : Numerator b} (h : scaledUnitary q M) :
    scaledUnitary q (conjugate M) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [conjugate_mul, conjugate_adjoint, conjugate_scaled_identity] using congrArg conjugate h.1
  · simpa only [conjugate_mul, conjugate_adjoint, conjugate_scaled_identity] using congrArg conjugate h.2.1
  · intro hc
    apply h.2.2
    intro i j
    have hij := hc i j
    change ((q : ℤ) ∣ (M i j).re + b * (M i j).im) ∧ ((q : ℤ) ∣ -(M i j).im) at hij
    have him : (q : ℤ) ∣ (M i j).im := dvd_neg.mp hij.2
    exact ⟨by simpa using dvd_sub hij.1 (dvd_mul_of_dvd_right him b), him⟩

variable {K : Type} [Field K] [NumberField K] [IsCMField K]

/-- The representative used in the right-coset Hecke sum is the inverse of the stored `M/q`. -/
def adelicInverseRepresentative (e : Coeff b ≃+* 𝓞 K)
    (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
    (q : ℕ) (hq : q ≠ 0) (M : Numerator b) (hM : scaledUnitary q M) : finU K 3 :=
  finPtHom ((rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹)

variable {n m : ℕ} (T : NeighborTable b n m)
variable (e : Coeff b ≃+* 𝓞 K)
variable (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
variable (q : ℕ) (hq : q ≠ 0) (hT : T.hasScaledUnitaryNumerators q)

def adelicCosets (i : Fin n) : finU K 3 ⧸ finiteUnitaryStandardLevel K 3 :=
  adelicInverseRepresentative e he q hq (T.numerator i) (hT i)

theorem adelicCosets_injective (h : T.noDuplicateCosets q) :
    Function.Injective (adelicCosets T e he q hq hT) := by
  intro i j hij
  by_contra hne
  exact (h i j hne) ((cosetCongruence_iff_inverseCoset_eq e he q hq
    (T.numerator i) (T.numerator j) (hT i) (hT j)).2 hij)

theorem adelicCosets_conjugation (h : T.conjugationMatches q) (j : Fin m) :
    (adelicInverseRepresentative e he q hq (conjugate (T.numerator (T.pairs j).first))
      (scaledUnitary_conjugate (hT (T.pairs j).first)) : finU K 3 ⧸ finiteUnitaryStandardLevel K 3) =
    adelicCosets T e he q hq hT (T.pairs j).partner :=
  (cosetCongruence_iff_inverseCoset_eq e he q hq _ _ _ _).1 (h j)

namespace Probe2

def cosets := adelicCosets table eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
  2 (by decide) unitaryNumerators

theorem cosets_injective : Function.Injective cosets :=
  adelicCosets_injective table eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
    2 (by decide) unitaryNumerators distinctCosets

theorem conjugate_coset (j : Fin 9) :
    (adelicInverseRepresentative eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
      2 (by decide) (conjugate (table.numerator (table.pairs j).first))
      (scaledUnitary_conjugate (unitaryNumerators (table.pairs j).first)) :
        finU (Kstar 3) 3 ⧸ finiteUnitaryStandardLevel (Kstar 3) 3) = cosets (table.pairs j).partner :=
  adelicCosets_conjugation table eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
    2 (by decide) unitaryNumerators matchedConjugates j

end Probe2

namespace Probe3

def cosets := adelicCosets table gaussianIntegerCoordinates gaussianIntegerCoordinates_conj
  3 (by decide) unitaryNumerators

theorem cosets_injective : Function.Injective cosets :=
  adelicCosets_injective table gaussianIntegerCoordinates gaussianIntegerCoordinates_conj
    3 (by decide) unitaryNumerators distinctCosets

theorem conjugate_coset (j : Fin 44) :
    (adelicInverseRepresentative gaussianIntegerCoordinates gaussianIntegerCoordinates_conj
      3 (by decide) (conjugate (table.numerator (table.pairs j).first))
      (scaledUnitary_conjugate (unitaryNumerators (table.pairs j).first)) :
        finU GaussianField 3 ⧸ finiteUnitaryStandardLevel GaussianField 3) =
    cosets (table.pairs j).partner :=
  adelicCosets_conjugation table gaussianIntegerCoordinates gaussianIntegerCoordinates_conj
    3 (by decide) unitaryNumerators matchedConjugates j

end Probe3

namespace Probe5

def cosets := adelicCosets table eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
  5 (by decide) unitaryNumerators

theorem cosets_injective : Function.Injective cosets :=
  adelicCosets_injective table eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
    5 (by decide) unitaryNumerators distinctCosets

theorem conjugate_coset (j : Fin 318) :
    (adelicInverseRepresentative eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
      5 (by decide) (conjugate (table.numerator (table.pairs j).first))
      (scaledUnitary_conjugate (unitaryNumerators (table.pairs j).first)) :
        finU (Kstar 3) 3 ⧸ finiteUnitaryStandardLevel (Kstar 3) 3) = cosets (table.pairs j).partner :=
  adelicCosets_conjugation table eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj
    5 (by decide) unitaryNumerators matchedConjugates j

end Probe5

#print axioms Probe2.cosets_injective
#print axioms Probe3.cosets_injective
#print axioms Probe5.cosets_injective
#print axioms Probe2.conjugate_coset
#print axioms Probe3.conjugate_coset
#print axioms Probe5.conjugate_coset

end

end K124.UnitaryNeighbors
