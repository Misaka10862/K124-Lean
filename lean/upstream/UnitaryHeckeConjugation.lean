import UnitaryPolynomialConjugation
import UnitaryHeckePreservesNegative
import HeckeAntisymmetry

/-! Hecke equivariance of conjugation and the actual negative eigenvector. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField InfinitePlace Formalism.UG UnitaryPolynomial
open GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af.Bc
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

variable {K : Type} [Field K] [NumberField K] [IsCMField K] {b : ℤ}
variable (e : Coeff b ≃+* 𝓞 K)
variable (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
variable (q : ℕ) (hq : q ≠ 0) (w : InfinitePlace K)

local notation "S" => finiteUnitaryStandardLevel K 3
local notation "ρ" => unitaryFullQuotientRepresentation K w 60
local notation "J" => exchangeQuotient ℂ 1 60

private theorem conjugate_inverse_numerator (M : Numerator b) (hM : scaledUnitary q M) :
    conjugateRationalUnitary K (rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹ =
      (rationalRepresentative (coefficientEmbedding e) he q hq (conjugate M)
        (scaledUnitary_conjugate hM))⁻¹ := by
  rw [← conjugateRationalUnitary_inv]
  apply congrArg Inv.inv
  apply Subtype.ext
  apply _root_.Units.ext
  apply Matrix.ext
  intro i j
  let c := (IsCMField.complexConj K).toRingHom
  change c ((q : K)⁻¹ * coefficientEmbedding e (M i j)) =
    (q : K)⁻¹ * coefficientEmbedding e (star (M i j))
  rw [map_mul, map_inv₀, map_natCast]
  exact congrArg ((q : K)⁻¹ * ·) (he (M i j)).symm

private theorem map_pair_sum_swapped {n : ℕ} (p : ConjugatePair n)
    (v u : Fin n → fullContractionQuotient ℂ 60)
    (hf : J (v p.first) = u p.partner) (hb : J (v p.partner) = u p.first) :
    J (∑ j : Fin p.weight, v (p.index j)) = ∑ j : Fin p.weight, u (p.index j) := by
  rcases p with ⟨a, b⟩
  cases b with
  | none =>
    change J (∑ j : Fin 1, v (if j.val = 0 then a else a)) =
      ∑ j : Fin 1, u (if j.val = 0 then a else a)
    change J (v a) = u a at hf
    simpa only [Fin.sum_univ_one, if_true, Fin.val_zero] using hf
  | some b =>
    change J (∑ j : Fin 2, v (if j.val = 0 then a else b)) =
      ∑ j : Fin 2, u (if j.val = 0 then a else b)
    change J (v a) = u b at hf
    change J (v b) = u a at hb
    simp [Fin.sum_univ_two, hf, hb, add_comm]

variable {n m : ℕ} (T : NeighborTable b n m) (hT : T.hasScaledUnitaryNumerators q)
variable (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime)
variable (hBasis : HasIntegralWittBasisAt (principalProbePlace K q hq hp)
  (principalProbePlace_conjugation q hq hp))
variable (hDistinct : T.noDuplicateCosets q)
variable (hComplete : Function.Surjective (storedLocalHeckeEmbedding q hq hp T e he hT hBasis hDistinct))
variable (hClass : Subsingleton (DoubleCoset.Quotient (ratFinU K 3 : Set (finU K 3))
  (finiteUnitaryStandardLevel K 3)))

local notation "C" => polynomialLevelConjugation K w 60 hClass
local notation "H" => storedRightCosetHecke q hq hp T e he hT hBasis hDistinct hComplete w

theorem storedRightCosetHecke_commutes_conjugation (hEnum : T.pairingEnumerates)
    (hPair : T.conjugationMatches q) (f : polynomialLevelForms K w 60) :
    H (C f) = C (H f) := by
  let values (v : polynomialLevelForms K w 60) (j : Fin n) :=
    v.val (adelicInverseRepresentative e he q hq (T.numerator j) (hT j))
  have valueAt (v : polynomialLevelForms K w 60) (M : Numerator b) (hM : scaledUnitary q M) :
      v.val (adelicInverseRepresentative e he q hq M hM) =
        ρ (rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹ (v.val 1) := by
    simpa only [mul_one, adelicInverseRepresentative] using v.property.1
      (rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹ (1 : finU K 3)
  have pairFirst (v : polynomialLevelForms K w 60) (j : Fin m) :
      J (values v (T.pairs j).first) = values (C v) (T.pairs j).partner := by
    let i := (T.pairs j).first
    let t := (T.pairs j).partner
    let M := T.numerator i
    let hM := hT i
    let hConj := scaledUnitary_conjugate hM
    let x := adelicInverseRepresentative e he q hq (conjugate M) hConj
    let y := adelicInverseRepresentative e he q hq (T.numerator t) (hT t)
    have hc : (x : finU K 3 ⧸ S) = y := adelicCosets_conjugation T e he q hq hT hPair j
    have hk : x⁻¹ * y ∈ S := QuotientGroup.eq.mp hc
    have hy : y = x * (x⁻¹ * y) := by group
    have hxy : (C v).val y = (C v).val x := by
      calc
        (C v).val y = (C v).val (x * (x⁻¹ * y)) := congrArg (C v).val hy
        _ = _ := (C v).property.2 _ hk x
    change J (v.val (adelicInverseRepresentative e he q hq M hM)) = (C v).val y
    calc
      _ = J (ρ (rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹ (v.val 1)) :=
        congrArg (fun a => J a) (valueAt v M hM)
      _ = ρ (rationalRepresentative (coefficientEmbedding e) he q hq (conjugate M) hConj)⁻¹
          ((C v).val 1) := by
        rw [exchangeQuotient_rationalUnitary, conjugate_inverse_numerator e he q hq,
          polynomialLevelConjugation_apply_one]
      _ = (C v).val x := (valueAt (C v) (conjugate M) hConj).symm
      _ = _ := hxy.symm
  have pairSecond (j : Fin m) : J (values f (T.pairs j).partner) = values (C f) (T.pairs j).first := by
    have h := congrArg (fun a => J a) (pairFirst (C f) j)
    rw [exchangeQuotient_involutive, polynomialLevelConjugation_involutive] at h
    exact h.symm
  apply (finiteUnitaryStandardLevelEvaluation K 3 ρ hClass).injective
  apply Subtype.ext
  change (H (C f)).val 1 = (C (H f)).val 1
  rw [polynomialLevelConjugation_apply_one]
  symm
  change J (∑ j : Fin n, f.val ((1 : finU K 3) *
    adelicInverseRepresentative e he q hq (T.numerator j) (hT j))) =
    ∑ j : Fin n, (C f).val ((1 : finU K 3) *
      adelicInverseRepresentative e he q hq (T.numerator j) (hT j))
  simp only [one_mul]
  change J (∑ j, values f j) = ∑ j, values (C f) j
  have hs (v : polynomialLevelForms K w 60) := Equiv.sum_comp (T.pairIndexEquiv hEnum) (values v)
  change ∀ v, (∑ j : T.Index, values v (T.originalIndex j)) = _ at hs
  rw [← hs f, ← hs (C f), Fintype.sum_sigma, Fintype.sum_sigma, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact map_pair_sum_swapped (T.pairs j) (values f) (values (C f)) (pairFirst f j) (pairSecond j)

/-- A full-level eigenvector distinct from its conjugate yields an eigenvector in
the actual negative space, with unchanged Hecke eigenvalue. -/
theorem storedRightCosetHecke_negativeEigenvector (hEnum : T.pairingEnumerates)
    (hPair : T.conjugationMatches q) (f : polynomialLevelForms K w 60) (a : ℂ)
    (hDistinctForm : f ≠ C f) (hEigen : H f = a • f) :
    ∃ u : negativePolynomialLevelForms K w 60, u ≠ 0 ∧
      storedRightCosetHeckeNegative e he q hq w T hT hp hBasis hDistinct hComplete hEnum hPair u = a • u := by
  obtain ⟨v, hv, hneg, heig⟩ := negativeHeckeEigenvector C H
    (polynomialLevelConjugation_involutive K w 60 hClass)
    (storedRightCosetHecke_commutes_conjugation e he q hq w T hT hp hBasis hDistinct hComplete
      hClass hEnum hPair) f a hDistinctForm hEigen
  refine ⟨⟨v, (polynomialLevelConjugation_neg_iff K w 60 hClass v).1 hneg⟩, ?_, Subtype.ext heig⟩
  intro hz
  exact hv (congrArg Subtype.val hz)

#print axioms storedRightCosetHecke_commutes_conjugation
#print axioms storedRightCosetHecke_negativeEigenvector

end

end K124.UnitaryNeighbors
