import UnitaryConcreteNeighborCosets
import UnitaryPolynomialHeckeEvaluation

/-! The numerator matrices give the scaled polynomial evaluation attached to
the inverse coset representatives, with field conjugation on real inputs. -/

namespace K124.UnitaryNeighbors

open Matrix MvPolynomial NumberField InfinitePlace UnitaryPolynomial
open Formalism.UG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {b : ℤ} {K : Type} [Field K] [NumberField K] [IsCMField K]
variable (e : Coeff b ≃+* 𝓞 K)
variable (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
variable (w : InfinitePlace K) (q : ℕ) (hq : q ≠ 0)

/-- Evaluate the stored numerator by scaling the translated null-cone point. -/
def neighborNumeratorPoint (M : Numerator b) (hM : scaledUnitary q M) (z : ContractionPoint) :
    ContractionPoint :=
  scaleContractionPoint (q : ℂ) (translateContractionPoint K w
    ((rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹) z)

theorem neighborNumeratorPoint_blocks (M : Numerator b) (hM : scaledUnitary q M) (z : ContractionPoint) :
    let B := (w.embedding.comp (coefficientEmbedding e)).mapMatrix M
    (neighborNumeratorPoint e he w q hq M hM z).x = B *ᵥ z.x ∧
      (neighborNumeratorPoint e he w q hq M hM z).y = conjugateEntries B *ᵥ z.y := by
  let g := rationalRepresentative (coefficientEmbedding e) he q hq M hM
  let A := unitaryArgument K w g⁻¹
  let B := (w.embedding.comp (coefficientEmbedding e)).mapMatrix M
  have hA : (q : ℂ) • A = B := by
    change (q : ℂ) • unitaryArgument K w g⁻¹ = B
    rw [unitaryArgument, inv_inv, show g.val.val = unscale (coefficientEmbedding e) q M from rfl]
    ext i j : 1
    change (q : ℂ) * w.embedding ((q : K)⁻¹ * coefficientEmbedding e (M i j)) =
      w.embedding (coefficientEmbedding e (M i j))
    rw [← map_natCast w.embedding q, ← map_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq),
      one_mul]
  have hStar : (q : ℂ) • conjugateEntries A = conjugateEntries B := by
    ext i j : 1
    change (q : ℂ) * (starRingEnd ℂ) (A i j) = (starRingEnd ℂ) (B i j)
    have h : (q : ℂ) * A i j = B i j := congrFun (congrFun hA i) j
    simpa only [map_mul, map_natCast] using congrArg (starRingEnd ℂ) h
  change (q : ℂ) • (A *ᵥ z.x) = B *ᵥ z.x ∧
    (q : ℂ) • (conjugateEntries A *ᵥ z.y) = conjugateEntries B *ᵥ z.y
  constructor
  · rw [← Matrix.smul_mulVec, hA]
  · rw [← Matrix.smul_mulVec, hStar]

/-- The value of the numerator action in bidegree `(61, 61)` contains the
factor `q^122`, with the right-coset inverse in the unscaled value. -/
theorem evaluate_neighborNumeratorPoint62 (M : Numerator b) (hM : scaledUnitary q M)
    (z : ContractionPoint) (p : fullContractionQuotient ℂ 60) :
    evaluateContractionQuotient 60 (neighborNumeratorPoint e he w q hq M hM z) p =
      (q : ℂ) ^ 122 * evaluateContractionQuotient 60 z (unitaryFullQuotientRepresentation K w 60
        ((rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹) p) := by
  rw [evaluate_unitaryFullQuotientRepresentation]
  exact evaluateContractionQuotient_scale 60 (q : ℂ) _ p

/-- Conjugation of the stored numerator conjugates both argument vectors at a
point whose coordinates are real. -/
theorem neighborNumeratorPoint_conjugation (M : Numerator b) (hM : scaledUnitary q M)
    (z : ContractionPoint) (hx : ∀ i, star (z.x i) = z.x i) (hy : ∀ i, star (z.y i) = z.y i) :
    let a := neighborNumeratorPoint e he w q hq M hM z
    let a' := neighborNumeratorPoint e he w q hq (conjugate M) (scaledUnitary_conjugate hM) z
    a'.x = star ∘ a.x ∧ a'.y = star ∘ a.y := by
  let c := starRingEnd ℂ
  let φ := w.embedding.comp (coefficientEmbedding e)
  let B := φ.mapMatrix M
  let a := neighborNumeratorPoint e he w q hq M hM z
  let a' := neighborNumeratorPoint e he w q hq (conjugate M) (scaledUnitary_conjugate hM) z
  have hB : φ.mapMatrix (conjugate M) = c.mapMatrix B := by
    ext i j : 1
    change w.embedding (coefficientEmbedding e (star (M i j))) = star (w.embedding (coefficientEmbedding e (M i j)))
    rw [he]
    exact IsCMField.complexEmbedding_complexConj K w.embedding _
  have hCC : c.mapMatrix (c.mapMatrix B) = B := Matrix.ext fun i j => star_star (B i j)
  have hX : c ∘ z.x = z.x := funext hx
  have hY : c ∘ z.y = z.y := funext hy
  have ha : a.x = B *ᵥ z.x ∧ a.y = c.mapMatrix B *ᵥ z.y :=
    neighborNumeratorPoint_blocks e he w q hq M hM z
  have ha' : a'.x = φ.mapMatrix (conjugate M) *ᵥ z.x ∧ a'.y =
      c.mapMatrix (φ.mapMatrix (conjugate M)) *ᵥ z.y :=
    neighborNumeratorPoint_blocks e he w q hq (conjugate M) (scaledUnitary_conjugate hM) z
  change a'.x = c ∘ a.x ∧ a'.y = c ∘ a.y
  constructor
  · rw [ha.1, ha'.1, hB]
    funext i
    have h := c.map_mulVec B z.x i
    change c ((B *ᵥ z.x) i) = (c.mapMatrix B *ᵥ (c ∘ z.x)) i at h
    rw [hX] at h
    exact h.symm
  · rw [ha.2, ha'.2, hB, hCC]
    funext i
    have h := c.map_mulVec (c.mapMatrix B) z.y i
    change c ((c.mapMatrix B *ᵥ z.y) i) = (c.mapMatrix (c.mapMatrix B) *ᵥ (c ∘ z.y)) i at h
    rw [hCC, hY] at h
    exact h.symm

theorem evaluate_conjugateNeighborNumeratorPoint (M : Numerator b) (hM : scaledUnitary q M)
    (z : ContractionPoint) (hx : ∀ i, star (z.x i) = z.x i) (hy : ∀ i, star (z.y i) = z.y i)
    (m : ℕ) (p : fullBidegree ℂ (m + 1)) (hp : MvPolynomial.map (starRingEnd ℂ) p.val = p.val) :
    evaluateContractionQuotient m
      (neighborNumeratorPoint e he w q hq (conjugate M) (scaledUnitary_conjugate hM) z)
      (contractionProjection ℂ 1 m p) =
    star (evaluateContractionQuotient m (neighborNumeratorPoint e he w q hq M hM z)
      (contractionProjection ℂ 1 m p)) := by
  rw [evaluateContractionQuotient_projection, evaluateContractionQuotient_projection]
  let a := neighborNumeratorPoint e he w q hq M hM z
  let a' := neighborNumeratorPoint e he w q hq (conjugate M) (scaledUnitary_conjugate hM) z
  let c := starRingEnd ℂ
  have hxy : a'.x = c ∘ a.x ∧ a'.y = c ∘ a.y :=
    neighborNumeratorPoint_conjugation e he w q hq M hM z hx hy
  have h : Sum.elim a'.x a'.y = c ∘ Sum.elim a.x a.y := by
    funext i
    cases i with
    | inl i => exact congrFun hxy.1 i
    | inr i => exact congrFun hxy.2 i
  change MvPolynomial.eval (Sum.elim a'.x a'.y) p.val = c (MvPolynomial.eval (Sum.elim a.x a.y) p.val)
  rw [MvPolynomial.map_eval, hp, h]

#print axioms neighborNumeratorPoint_blocks
#print axioms evaluate_neighborNumeratorPoint62
#print axioms neighborNumeratorPoint_conjugation
#print axioms evaluate_conjugateNeighborNumeratorPoint

end

end K124.UnitaryNeighbors
