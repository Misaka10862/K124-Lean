import UnitaryMatrixPolynomials
import UnitaryPolynomialQuotient
import UnitaryRationalStabilizer
import Mathlib.RepresentationTheory.Basic

/-! The rational unitary group acts on the full polynomial contraction quotient. -/

namespace K124.UnitaryPolynomial

open NumberField InfinitePlace Matrix MvPolynomial
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped ComplexConjugate

noncomputable section

abbrev fullContractionQuotient (F : Type*) [CommRing F] (m : ℕ) := contractionQuotient F 1 m

variable (K : Type) [Field K] [NumberField K] [IsCMField K]

/-- The argument matrix for the action on polynomials is the inverse of the
rational unitary matrix, embedded in the complex coefficient field. -/
def unitaryArgument (w : InfinitePlace K) (g : UE K 3) : CoordinateMatrix ℂ :=
  w.embedding.mapMatrix (g⁻¹).val.val

abbrev conjugateEntries (A : CoordinateMatrix ℂ) := (starRingEnd ℂ).mapMatrix A

private theorem unitaryArgument_one (w : InfinitePlace K) : unitaryArgument K w 1 = 1 := by
  unfold unitaryArgument
  rw [inv_one]
  exact map_one w.embedding.mapMatrix

private theorem unitaryArgument_mul (w : InfinitePlace K) (g h : UE K 3) :
    unitaryArgument K w (g * h) = unitaryArgument K w h * unitaryArgument K w g := by
  unfold unitaryArgument
  rw [_root_.mul_inv_rev]
  exact map_mul w.embedding.mapMatrix (h⁻¹).val.val (g⁻¹).val.val

theorem unitaryArgument_transpose_mul (w : InfinitePlace K) (g : UE K 3) :
    (unitaryArgument K w g)ᵀ * conjugateEntries (unitaryArgument K w g) = 1 := by
  let M := (g⁻¹).val.val
  let c := (IsCMField.complexConj K).toRingHom
  have hU : (c.mapMatrix M)ᵀ * M = 1 := by
    have h := (g⁻¹).property
    change ((c.mapMatrix M)ᵀ * 1) * M = 1 at h
    simpa only [mul_one] using h
  have hC : w.embedding.mapMatrix (c.mapMatrix M) = conjugateEntries (w.embedding.mapMatrix M) := by
    apply Matrix.ext
    intro i j
    exact IsCMField.complexEmbedding_complexConj K w.embedding (M i j)
  have h := congrArg w.embedding.mapMatrix hU
  rw [map_mul, map_one] at h
  change (w.embedding.mapMatrix (c.mapMatrix M))ᵀ * w.embedding.mapMatrix M = 1 at h
  rw [hC] at h
  change (w.embedding.mapMatrix M)ᵀ * conjugateEntries (w.embedding.mapMatrix M) = 1
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]
    using congrArg Matrix.transpose h

private def matrixSubstitutionLinear (A B : CoordinateMatrix ℂ) (m : ℕ) :
    fullBidegree ℂ m →ₗ[ℂ] fullBidegree ℂ m :=
  ((matrixSubstitution A B).toLinearMap.comp (fullBidegree ℂ m).subtype).codRestrict
    (fullBidegree ℂ m) (matrixSubstitution_mem_fullBidegree A B m)

/-- On bidegree polynomials the rational group acts by inverse substitution. -/
def unitaryBidegreeRepresentation (w : InfinitePlace K) (m : ℕ) :
    Representation ℂ (UE K 3) (fullBidegree ℂ m) where
  toFun g := matrixSubstitutionLinear (unitaryArgument K w g) (conjugateEntries (unitaryArgument K w g)) m
  map_one' := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change matrixSubstitution (unitaryArgument K w 1) (conjugateEntries (unitaryArgument K w 1)) p.val = p.val
    have hC : conjugateEntries 1 = 1 := map_one (starRingEnd ℂ).mapMatrix
    rw [unitaryArgument_one, hC, matrixSubstitution_one] <;> rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    let A := unitaryArgument K w g
    let B := unitaryArgument K w h
    change matrixSubstitution (unitaryArgument K w (g * h))
      (conjugateEntries (unitaryArgument K w (g * h))) p.val =
      matrixSubstitution A (conjugateEntries A) (matrixSubstitution B (conjugateEntries B) p.val)
    rw [unitaryArgument_mul]
    change matrixSubstitution (B * A) (conjugateEntries (B * A)) p.val = _
    have hC : conjugateEntries (B * A) = conjugateEntries B * conjugateEntries A :=
      map_mul (starRingEnd ℂ).mapMatrix B A
    rw [hC]
    exact (congrArg (fun T : MvPolynomial Variables ℂ →ₐ[ℂ] MvPolynomial Variables ℂ => T p.val)
      (matrixSubstitution_comp A (conjugateEntries A) B (conjugateEntries B))).symm

theorem unitaryBidegreeRepresentation_apply_val (w : InfinitePlace K) (m : ℕ) (g : UE K 3)
    (p : fullBidegree ℂ m) : (unitaryBidegreeRepresentation K w m g p).val =
      matrixSubstitution (unitaryArgument K w g) (conjugateEntries (unitaryArgument K w g)) p.val := rfl

theorem unitaryBidegreeRepresentation_contraction (w : InfinitePlace K) (m : ℕ) (g : UE K 3)
    (p : fullBidegree ℂ m) :
    contractionMap ℂ 1 m (unitaryBidegreeRepresentation K w m g p) =
      unitaryBidegreeRepresentation K w (m + 1) g (contractionMap ℂ 1 m p) := by
  apply Subtype.ext
  let A := unitaryArgument K w g
  change contraction ℂ * matrixSubstitution A (conjugateEntries A) p.val =
    matrixSubstitution A (conjugateEntries A) (contraction ℂ * p.val)
  rw [map_mul, matrixSubstitution_contraction _ _ (unitaryArgument_transpose_mul K w g)]

/-- The actual rational unitary action descends through the contraction relation. -/
def unitaryFullQuotientRepresentation (w : InfinitePlace K) (m : ℕ) :
    Representation ℂ (UE K 3) (fullContractionQuotient ℂ m) :=
  (unitaryBidegreeRepresentation K w (m + 1)).quotient (LinearMap.range (contractionMap ℂ 1 m))
    (by
      intro g p hp
      obtain ⟨q, rfl⟩ := hp
      exact ⟨unitaryBidegreeRepresentation K w m g q,
        unitaryBidegreeRepresentation_contraction K w m g q⟩)

theorem unitaryFullQuotientRepresentation_projection (w : InfinitePlace K) (m : ℕ) (g : UE K 3)
    (p : fullBidegree ℂ (m + 1)) :
    unitaryFullQuotientRepresentation K w m g (contractionProjection ℂ 1 m p) =
      contractionProjection ℂ 1 m (unitaryBidegreeRepresentation K w (m + 1) g p) := rfl

theorem eval_unitaryBidegreeRepresentation (w : InfinitePlace K) (m : ℕ) (g : UE K 3)
    (x y : Fin 3 → ℂ) (p : fullBidegree ℂ m) :
    MvPolynomial.eval (Sum.elim x y) (unitaryBidegreeRepresentation K w m g p).val =
      MvPolynomial.eval (Sum.elim (unitaryArgument K w g *ᵥ x)
        (conjugateEntries (unitaryArgument K w g) *ᵥ y)) p.val :=
  eval_matrixSubstitution _ _ x y p.val

#print axioms unitaryArgument_transpose_mul
#print axioms unitaryBidegreeRepresentation
#print axioms unitaryBidegreeRepresentation_contraction
#print axioms unitaryFullQuotientRepresentation
#print axioms unitaryFullQuotientRepresentation_projection
#print axioms eval_unitaryBidegreeRepresentation

end

end K124.UnitaryPolynomial
