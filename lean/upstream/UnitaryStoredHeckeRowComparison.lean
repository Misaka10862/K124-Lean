import UnitaryStoredRowInput
import UnitaryQuadraticSeedEvaluation
import UnitaryStoredHeckeTrace
import UnitaryNegativeFormsDimension

/-! Compare a checked integer row with the scaled adelic Hecke evaluation. -/

namespace K124.UnitaryNeighbors

open Matrix MvPolynomial NumberField InfinitePlace Formalism.UG UnitaryPolynomial
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open QuadraticNeighborRowCertificate
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {b : ℤ} {K : Type} [Field K] [NumberField K] [IsCMField K]
variable (e : Coeff b ≃+* 𝓞 K)
variable (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
variable (w : InfinitePlace K) (q : ℕ) (hq : q ≠ 0)

private theorem cast_trace_eq_add_star
    (hConj : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
    (x : Coeff b) :
    ((QuadraticOrbitTraceRows.Tr x : ℤ) : ℂ) =
      (w.embedding.comp (coefficientEmbedding e)) x +
        star ((w.embedding.comp (coefficientEmbedding e)) x) := by
  let φ := w.embedding.comp (coefficientEmbedding e)
  have hcast : φ.comp (QuadraticOrbitTraceRows.embed b) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  have hconj : φ (star x) = star (φ x) := by
    change w.embedding (coefficientEmbedding e (star x)) = star (w.embedding (coefficientEmbedding e x))
    rw [hConj]
    exact IsCMField.complexEmbedding_complexConj K w.embedding _
  calc
    _ = (φ.comp (QuadraticOrbitTraceRows.embed b)) (QuadraticOrbitTraceRows.Tr x) :=
      congrArg (fun f : ℤ →+* ℂ => f (QuadraticOrbitTraceRows.Tr x)) hcast.symm
    _ = _ := by
      rw [RingHom.comp_apply, QuadraticOrbitTraceRows.embed_trace, map_add, hconj]

variable {n m d : ℕ} (T : NeighborTable b n m) (hT : T.hasScaledUnitaryNumerators q)
variable (s : OrbitEvaluationSetup d) (r : ℕ)
variable (i c : Fin d) (hz : (s.points i).null) (ha : (s.seeds c).allowed r 61)

private theorem storedQuadraticRow_cast_eq_paired_values
    (ht : s.termsMatch) (f : polynomialLevelForms K w 60)
    (hf : f.val 1 = diagonalFullQuotientMap r 60
      (signedOrbitClass r 60 ((s.seeds c).toSeed r 61 ha)).val) :
    let z := (s.points i).toPoint hz
    let values := fun j : Fin n => numeratorValue e he q hq w f z (T.numerator j) (hT j)
    ((readZero (storedQuadraticRow s T i) c.val : ℤ) : ℂ) =
      ∑ j : Fin m, (T.pairs j).weight •
        (values (T.pairs j).first + star (values (T.pairs j).first)) := by
  intro z values
  rw [storedQuadraticRow_entry s T ht i c]
  change (Int.castRingHom ℂ) (∑ j : Fin m, ((T.pairs j).weight : ℤ) *
    QuadraticOrbitTraceRows.Tr (neighborValue (T.numerator (T.pairs j).first)
      (s.points i).x (s.points i).y (s.seeds c).a (s.seeds c).b)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let u := (T.pairs j).first
  let a := neighborValue (T.numerator u) (s.points i).x (s.points i).y
    (s.seeds c).a (s.seeds c).b
  let φ := w.embedding.comp (coefficientEmbedding e)
  have hv : values u = φ a := by
    change evaluateContractionQuotient 60
      (neighborNumeratorPoint e he w q hq (T.numerator u) (hT u) z) (f.val 1) = _
    rw [hf]
    exact evaluate_storedSeed_neighbor e he w q hq r 60 (s.points i) hz
      (T.numerator u) (hT u) (s.seeds c) ha
  change (Int.castRingHom ℂ) (((T.pairs j).weight : ℤ) * QuadraticOrbitTraceRows.Tr a) =
    (T.pairs j).weight • (values u + star (values u))
  rw [map_mul, hv]
  change (((T.pairs j).weight : ℤ) : ℂ) * ((QuadraticOrbitTraceRows.Tr a : ℤ) : ℂ) = _
  rw [cast_trace_eq_add_star e w he a]
  simp only [Int.cast_natCast, nsmul_eq_mul, φ]

/-- Given an exact row check and conjugate pairing, the archived entry is the
evaluation of the specified adelic Hecke sum with the factor `q^122`. -/
theorem storedHeckeEvaluation_eq_archive_entry
    (ht : s.termsMatch) (f : polynomialLevelForms K w 60)
    (hf : f.val 1 = diagonalFullQuotientMap r 60
      (signedOrbitClass r 60 ((s.seeds c).toSeed r 61 ha)).val)
    (p : fullBidegree ℂ 61) (hp : MvPolynomial.map (starRingEnd ℂ) p.val = p.val)
    (hLift : contractionProjection ℂ 1 60 p = f.val 1)
    (hEnum : T.pairingEnumerates) (hPair : T.conjugationMatches q)
    (A : Matrix (Fin d) (Fin d) ℤ)
    (hentry : readZero (storedQuadraticRow s T i) c.val = 2 * A i c)
    (perm : finiteUnitaryStandardLevel K 3 → Equiv.Perm (Fin n))
    (factor : finiteUnitaryStandardLevel K 3 → Fin n → finiteUnitaryStandardLevel K 3)
    (hPerm : ∀ (l : finiteUnitaryStandardLevel K 3) (k : Fin n),
      (l : finU K 3) * adelicInverseRepresentative e he q hq (T.numerator k) (hT k) =
        adelicInverseRepresentative e he q hq (T.numerator (perm l k)) (hT (perm l k)) *
          (factor l k : finU K 3)) :
    (q : ℂ) ^ 122 * evaluateContractionQuotient 60 ((s.points i).toPoint hz)
      ((rightCosetHecke finPtHom (unitaryFullQuotientRepresentation K w 60) (finiteUnitaryStandardLevel K 3)
        (fun j : Fin n => adelicInverseRepresentative e he q hq (T.numerator j) (hT j))
        perm factor hPerm f).val 1) = (A i c : ℂ) := by
  let z := (s.points i).toPoint hz
  have hx (j : Fin 3) : star (z.x j) = z.x j := by
    change star (((s.points i).x j : ℤ) : ℂ) = _
    exact star_intCast _
  have hy (j : Fin 3) : star (z.y j) = z.y j := by
    change star (((s.points i).y j : ℤ) : ℂ) = _
    exact star_intCast _
  have hpaired := numeratorValues_paired_sum e he q hq w T hT f z hx hy p hp hLift hEnum hPair
  have hrow := storedQuadraticRow_cast_eq_paired_values e he w q hq T hT s r i c hz ha ht f hf
  have hcast : ((readZero (storedQuadraticRow s T i) c.val : ℤ) : ℂ) = (2 : ℂ) * (A i c : ℂ) := by
    exact_mod_cast hentry
  have hscale := evaluate_storedRightCosetHecke e he q hq w T hT f z perm factor hPerm
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  calc
    _ = (2 : ℕ) • (∑ j : Fin n, numeratorValue e he q hq w f z (T.numerator j) (hT j)) := by
      rw [hscale, two_nsmul, two_mul]
    _ = _ := hpaired.trans (hrow.symm.trans hcast)

#print axioms storedHeckeEvaluation_eq_archive_entry

end

end K124.UnitaryNeighbors
