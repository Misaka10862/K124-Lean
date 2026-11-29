import UnitaryHeckeProbes62
import UnitaryNegativeFormsDimension

/-! The full Hecke sum preserves the negative exchange space. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField InfinitePlace Formalism.UG UnitaryPolynomial MvPolynomial
open GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af.Bc
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

variable {K : Type} [Field K] [NumberField K] [IsCMField K] {b : ℤ}
variable (e : Coeff b ≃+* 𝓞 K)
variable (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
variable (q : ℕ) (hq : q ≠ 0) (w : InfinitePlace K)

local notation "S" => finiteUnitaryStandardLevel K 3
local notation "ρ" => unitaryFullQuotientRepresentation K w 60
local notation "J" => exchangeQuotient ℂ 1 60

private theorem exchange_numerator_action (M : Numerator b) (hM : scaledUnitary q M)
    (x : fullContractionQuotient ℂ 60) :
    J (ρ (rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹ x) =
      ρ (rationalRepresentative (coefficientEmbedding e) he q hq (conjugate M)
        (scaledUnitary_conjugate hM))⁻¹ (J x) := by
  let g := (rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹
  let g' := (rationalRepresentative (coefficientEmbedding e) he q hq (conjugate M)
    (scaledUnitary_conjugate hM))⁻¹
  let A := unitaryArgument K w g
  have hA : unitaryArgument K w g' = conjugateEntries A := by
    change unitaryArgument K w (rationalRepresentative (coefficientEmbedding e) he q hq
      (conjugate M) (scaledUnitary_conjugate hM))⁻¹ =
        conjugateEntries (unitaryArgument K w (rationalRepresentative (coefficientEmbedding e)
          he q hq M hM)⁻¹)
    simp only [unitaryArgument, inv_inv, rationalRepresentative_val]
    ext i j : 1
    change w.embedding ((q : K)⁻¹ * coefficientEmbedding e (star (M i j))) =
      star (w.embedding ((q : K)⁻¹ * coefficientEmbedding e (M i j)))
    let c := (IsCMField.complexConj K).toRingHom
    have h : (q : K)⁻¹ * coefficientEmbedding e (star (M i j)) =
        c ((q : K)⁻¹ * coefficientEmbedding e (M i j)) := by
      rw [map_mul, map_inv₀, map_natCast]
      exact congrArg ((q : K)⁻¹ * ·) (he (M i j))
    exact (congrArg w.embedding h).trans
      (IsCMField.complexEmbedding_complexConj K w.embedding _)
  have hStar : conjugateEntries (conjugateEntries A) = A :=
    Matrix.ext fun i j => star_star (A i j)
  have hs : Function.Surjective (contractionProjection ℂ 1 60) :=
    LinearMap.range_eq_top.mp (Submodule.range_mkQ _)
  obtain ⟨p, rfl⟩ := hs x
  change J (ρ g (contractionProjection ℂ 1 60 p)) =
    ρ g' (contractionProjection ℂ 1 60 (exchangeBidegree ℂ 1 61 p))
  rw [unitaryFullQuotientRepresentation_projection, unitaryFullQuotientRepresentation_projection]
  apply congrArg (contractionProjection ℂ 1 60)
  apply Subtype.ext
  change rename variableExchange (matrixSubstitution A (conjugateEntries A) p.val) =
    matrixSubstitution (unitaryArgument K w g') (conjugateEntries (unitaryArgument K w g'))
      (rename variableExchange p.val)
  rw [hA, hStar]
  exact congrArg (fun h : MvPolynomial Variables ℂ →ₐ[ℂ] MvPolynomial Variables ℂ => h p.val)
    (matrixSubstitution_exchange A (conjugateEntries A))

private theorem map_pair_sum_neg {n : ℕ} (p : ConjugatePair n)
    (v : Fin n → fullContractionQuotient ℂ 60)
    (hf : J (v p.first) = -v p.partner) (hb : J (v p.partner) = -v p.first) :
    J (∑ j : Fin p.weight, v (p.index j)) = -(∑ j : Fin p.weight, v (p.index j)) := by
  rcases p with ⟨a, b⟩
  cases b with
  | none =>
    change J (∑ j : Fin 1, v (if j.val = 0 then a else a)) =
      -(∑ j : Fin 1, v (if j.val = 0 then a else a))
    change J (v a) = -v a at hf
    simpa only [Fin.sum_univ_one, if_true, Fin.val_zero] using hf
  | some b =>
    change J (∑ j : Fin 2, v (if j.val = 0 then a else b)) =
      -(∑ j : Fin 2, v (if j.val = 0 then a else b))
    change J (v a) = -v b at hf
    change J (v b) = -v a at hb
    simp [Fin.sum_univ_two, hf, hb, add_comm]

variable {n m : ℕ} (T : NeighborTable b n m) (hT : T.hasScaledUnitaryNumerators q)
variable (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime)
variable (hBasis : HasIntegralWittBasisAt (principalProbePlace K q hq hp)
  (principalProbePlace_conjugation q hq hp))
variable (hDistinct : T.noDuplicateCosets q)
variable (hComplete : Function.Surjective (storedLocalHeckeEmbedding q hq hp T e he hT hBasis hDistinct))

/-- Exchange permutes the contributions up to sign, using checked right-coset conjugation. -/
theorem storedRightCosetHecke_preserves_negative
    (hEnum : T.pairingEnumerates) (hPair : T.conjugationMatches q)
    (f : negativePolynomialLevelForms K w 60) :
    storedRightCosetHecke q hq hp T e he hT hBasis hDistinct hComplete w f.val ∈
      negativePolynomialLevelForms K w 60 := by
  let values := fun j : Fin n => f.val.val (adelicInverseRepresentative e he q hq (T.numerator j) (hT j))
  have hneg : J (f.val.val 1) = -f.val.val 1 := f.property
  have valueAt (M : Numerator b) (hM : scaledUnitary q M) :
      f.val.val (adelicInverseRepresentative e he q hq M hM) =
        ρ (rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹ (f.val.val 1) := by
    simpa only [mul_one, adelicInverseRepresentative] using f.val.property.1
      (rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹ (1 : finU K 3)
  have pairFirst (j : Fin m) : J (values (T.pairs j).first) = -values (T.pairs j).partner := by
    let i := (T.pairs j).first
    let t := (T.pairs j).partner
    let M := T.numerator i
    let x := adelicInverseRepresentative e he q hq (conjugate M) (scaledUnitary_conjugate (hT i))
    let y := adelicInverseRepresentative e he q hq (T.numerator t) (hT t)
    have hc : (x : finU K 3 ⧸ S) = y := adelicCosets_conjugation T e he q hq hT hPair j
    have hk : x⁻¹ * y ∈ S := QuotientGroup.eq.mp hc
    have hy : y = x * (x⁻¹ * y) := by group
    have hxy : f.val.val y = f.val.val x := by
      calc
        f.val.val y = f.val.val (x * (x⁻¹ * y)) := congrArg f.val.val hy
        _ = _ := f.val.property.2 _ hk x
    change J (f.val.val (adelicInverseRepresentative e he q hq M (hT i))) = -f.val.val y
    rw [valueAt, exchange_numerator_action e he q hq w M (hT i), hneg, map_neg, hxy]
    exact congrArg Neg.neg (valueAt (conjugate M) (scaledUnitary_conjugate (hT i))).symm
  have pairSecond (j : Fin m) : J (values (T.pairs j).partner) = -values (T.pairs j).first := by
    have h := congrArg (fun x => J x) (pairFirst j)
    rw [exchangeQuotient_involutive, map_neg] at h
    simpa only [neg_neg] using (congrArg Neg.neg h).symm
  change J (∑ j : Fin n, f.val.val ((1 : finU K 3) *
    adelicInverseRepresentative e he q hq (T.numerator j) (hT j))) =
    -(∑ j : Fin n, f.val.val ((1 : finU K 3) *
      adelicInverseRepresentative e he q hq (T.numerator j) (hT j)))
  simp only [one_mul]
  change J (∑ j, values j) = -(∑ j, values j)
  have hsum := Equiv.sum_comp (T.pairIndexEquiv hEnum) values
  change ∑ j : T.Index, values (T.originalIndex j) = _ at hsum
  rw [← hsum, Fintype.sum_sigma, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact map_pair_sum_neg (T.pairs j) values (pairFirst j) (pairSecond j)

/-- The same actual operator, restricted to exchange sign `-1`. -/
def storedRightCosetHeckeNegative (hEnum : T.pairingEnumerates) (hPair : T.conjugationMatches q) :
    negativePolynomialLevelForms K w 60 →ₗ[ℂ] negativePolynomialLevelForms K w 60 :=
  ((storedRightCosetHecke q hq hp T e he hT hBasis hDistinct hComplete w).comp
    (negativePolynomialLevelForms K w 60).subtype).codRestrict _
      (storedRightCosetHecke_preserves_negative e he q hq w T hT hp hBasis hDistinct hComplete hEnum hPair)

#print axioms storedRightCosetHecke_preserves_negative
#print axioms storedRightCosetHeckeNegative

end

end K124.UnitaryNeighbors
