import UnitaryNeighborPolynomialEvaluation
import UnitaryNeighborTrace

/-! Evaluate the finite adelic Hecke sum using the paired numerator list. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField InfinitePlace Formalism.UG UnitaryPolynomial
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K] [IsCMField K] {b : ℤ}
variable (e : Coeff b ≃+* 𝓞 K)
variable (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
variable (q : ℕ) (hq : q ≠ 0) (w : InfinitePlace K)

local notation "G" => finU K 3
local notation "S" => finiteUnitaryStandardLevel K 3
local notation "ρ" => unitaryFullQuotientRepresentation K w 60
local notation "F" => eqvM finPtHom ρ S

private theorem form_eq_of_rightCoset (f : F) {x y : G} (h : (x : G ⧸ S) = y) :
    f.val x = f.val y := by
  let k := x⁻¹ * y
  have hk : k ∈ S := QuotientGroup.eq.mp h
  have hEq : y = x * k := by dsimp [k]; group
  rw [hEq, f.property.2 k hk x]

def numeratorValue (f : F) (z : ContractionPoint) (M : Numerator b) (hM : scaledUnitary q M) : ℂ :=
  evaluateContractionQuotient 60 (neighborNumeratorPoint e he w q hq M hM z) (f.val 1)

theorem numeratorValue_eq_scaled_value (f : F) (z : ContractionPoint)
    (M : Numerator b) (hM : scaledUnitary q M) :
    numeratorValue e he q hq w f z M hM = (q : ℂ) ^ 122 *
      evaluateContractionQuotient 60 z (f.val (adelicInverseRepresentative e he q hq M hM)) := by
  let γ := (rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹
  have hValue : f.val (finPtHom γ) = ρ γ (f.val 1) := by
    simpa only [mul_one] using f.property.1 γ (1 : G)
  change evaluateContractionQuotient 60 (neighborNumeratorPoint e he w q hq M hM z) (f.val 1) = _
  rw [evaluate_neighborNumeratorPoint62]
  change (q : ℂ) ^ 122 * evaluateContractionQuotient 60 z (ρ γ (f.val 1)) =
    (q : ℂ) ^ 122 * evaluateContractionQuotient 60 z (f.val (finPtHom γ))
  rw [hValue]

variable {n m : ℕ} (T : NeighborTable b n m) (hT : T.hasScaledUnitaryNumerators q)

theorem numeratorValues_paired_sum (f : F) (z : ContractionPoint)
    (hx : ∀ i, star (z.x i) = z.x i) (hy : ∀ i, star (z.y i) = z.y i)
    (p : fullBidegree ℂ 61) (hp : MvPolynomial.map (starRingEnd ℂ) p.val = p.val)
    (hLift : contractionProjection ℂ 1 60 p = f.val 1)
    (hEnum : T.pairingEnumerates) (hPair : T.conjugationMatches q) :
    let value := fun i : Fin n => numeratorValue e he q hq w f z (T.numerator i) (hT i)
    (2 : ℕ) • (∑ i, value i) =
      ∑ j, (T.pairs j).weight • (value (T.pairs j).first + star (value (T.pairs j).first)) := by
  intro value
  apply T.double_sum_eq_weighted_conjugates value hEnum
  intro j
  let a := (T.pairs j).first
  let d := (T.pairs j).partner
  let M := T.numerator a
  have hCoset := adelicCosets_conjugation T e he q hq hT hPair j
  have hv := form_eq_of_rightCoset w f hCoset
  calc
    value d = numeratorValue e he q hq w f z (conjugate M) (scaledUnitary_conjugate (hT a)) := by
      change numeratorValue e he q hq w f z (T.numerator d) (hT d) = _
      rw [numeratorValue_eq_scaled_value, numeratorValue_eq_scaled_value, hv]
    _ = star (value a) := by
      change evaluateContractionQuotient 60 _ (f.val 1) =
        star (evaluateContractionQuotient 60 _ (f.val 1))
      rw [← hLift]
      exact evaluate_conjugateNeighborNumeratorPoint e he w q hq M (hT a) z hx hy 60 p hp

theorem evaluate_storedRightCosetHecke (f : F) (z : ContractionPoint)
    (perm : S → Equiv.Perm (Fin n)) (factor : S → Fin n → S)
    (hPerm : ∀ (l : S) (i : Fin n),
      (l : G) * adelicInverseRepresentative e he q hq (T.numerator i) (hT i) =
        adelicInverseRepresentative e he q hq (T.numerator (perm l i)) (hT (perm l i)) * (factor l i : G)) :
    (q : ℂ) ^ 122 * evaluateContractionQuotient 60 z
      ((rightCosetHecke finPtHom ρ S
        (fun i => adelicInverseRepresentative e he q hq (T.numerator i) (hT i))
        perm factor hPerm f).val 1) =
      ∑ i, numeratorValue e he q hq w f z (T.numerator i) (hT i) := by
  change (q : ℂ) ^ 122 * evaluateContractionQuotient 60 z
    (∑ i, f.val (1 * adelicInverseRepresentative e he q hq (T.numerator i) (hT i))) = _
  simp only [one_mul, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (numeratorValue_eq_scaled_value e he q hq w f z (T.numerator i) (hT i)).symm

#print axioms numeratorValues_paired_sum
#print axioms evaluate_storedRightCosetHecke

end

end K124.UnitaryNeighbors
