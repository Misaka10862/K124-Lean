import UnitaryNegativeFormsDimension
import AlgebraicFormsArchimedeanType

/-! The compact real unitary group acts on the exact polynomial coefficient space. -/

namespace K124.UnitaryPolynomial

open NumberField InfinitePlace Matrix MvPolynomial
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open private matrixSubstitutionLinear from UnitaryFullPolynomialRepresentation
open private contractionProjectionSurjective from UnitaryPolynomialQuotient

/-- The compact rank-three unitary group at the complex embedding. -/
abbrev CompactUnitaryThree := UJ (starRingEnd ℂ) (1 : Matrix (Fin 3) (Fin 3) ℂ)

private def archArgument (g : CompactUnitaryThree) : CoordinateMatrix ℂ := (g⁻¹).val.val

private theorem archArgument_transpose (g : CompactUnitaryThree) :
    (archArgument g)ᵀ * conjugateEntries (archArgument g) = 1 := by
  have hu := (g⁻¹).property
  change (conjugateEntries (archArgument g))ᵀ * 1 * archArgument g = 1 at hu
  rw [mul_one] at hu
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]
    using congrArg Matrix.transpose hu

private def compactUnitaryBidegree (m : ℕ) :
    Representation ℂ CompactUnitaryThree (fullBidegree ℂ m) where
  toFun g := matrixSubstitutionLinear (archArgument g) (conjugateEntries (archArgument g)) m
  map_one' := by
    apply LinearMap.ext
    intro P
    apply Subtype.ext
    change matrixSubstitution (archArgument 1) (conjugateEntries (archArgument 1)) P.val = P.val
    have hA : archArgument 1 = 1 := by simp [archArgument]
    have hC : conjugateEntries 1 = 1 := map_one (starRingEnd ℂ).mapMatrix
    rw [hA, hC, matrixSubstitution_one] <;> rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro P
    apply Subtype.ext
    let A := archArgument g
    let B := archArgument h
    have hMul : archArgument (g * h) = B * A := by
      change ((g * h)⁻¹).val.val = (h⁻¹).val.val * (g⁻¹).val.val
      rw [_root_.mul_inv_rev]
      rfl
    change matrixSubstitution (archArgument (g * h)) (conjugateEntries (archArgument (g * h))) P.val =
      matrixSubstitution A (conjugateEntries A) (matrixSubstitution B (conjugateEntries B) P.val)
    have hC : conjugateEntries (B * A) = conjugateEntries B * conjugateEntries A :=
      map_mul (starRingEnd ℂ).mapMatrix B A
    rw [hMul, hC]
    exact (congrArg (fun T : MvPolynomial Variables ℂ →ₐ[ℂ] MvPolynomial Variables ℂ => T P.val)
      (matrixSubstitution_comp A (conjugateEntries A) B (conjugateEntries B))).symm

private theorem arch_contraction (m : ℕ) (g : CompactUnitaryThree) (P : fullBidegree ℂ m) :
    contractionMap ℂ 1 m (compactUnitaryBidegree m g P) =
      compactUnitaryBidegree (m + 1) g (contractionMap ℂ 1 m P) := by
  apply Subtype.ext
  let A := archArgument g
  change contraction ℂ * matrixSubstitution A (conjugateEntries A) P.val =
    matrixSubstitution A (conjugateEntries A) (contraction ℂ * P.val)
  rw [map_mul, matrixSubstitution_contraction _ _ (archArgument_transpose g)]

/-- The polynomial contraction quotient with the actual archimedean action. -/
def compactUnitaryQuotient (m : ℕ) :
    Representation ℂ CompactUnitaryThree (fullContractionQuotient ℂ m) :=
  (compactUnitaryBidegree (m + 1)).quotient (LinearMap.range (contractionMap ℂ 1 m))
    (by
      intro g P hP
      obtain ⟨Q, rfl⟩ := hP
      exact ⟨compactUnitaryBidegree m g Q, arch_contraction m g Q⟩)

variable (K : Type) [Field K] [NumberField K] [IsCMField K]

/-- The rational unitary group maps to its compact real group by entrywise embedding. -/
def complexUnitaryEmbedding (w : InfinitePlace K) : UE K 3 →* CompactUnitaryThree where
  toFun g := ⟨bc w.embedding g.val, by
    let M := w.embedding.mapMatrix g.val.val
    have h := unitaryArgument_transpose_mul K w g⁻¹
    have ht : Mᵀ * conjugateEntries M = 1 := by simpa [M, unitaryArgument] using h
    have hC : (conjugateEntries M)ᵀ * M = 1 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]
        using congrArg Matrix.transpose ht
    change (conjugateEntries M)ᵀ * 1 * M = 1
    rwa [mul_one]⟩
  map_one' := Subtype.ext (map_one (bc w.embedding))
  map_mul' g h := Subtype.ext (map_mul (bc w.embedding) g.val h.val)

/-- Restricting the compact action recovers exactly the rational coefficient
representation defining the stored Hecke matrices. -/
theorem compactUnitaryQuotient_comp (w : InfinitePlace K) (m : ℕ) :
    (compactUnitaryQuotient m).comp (complexUnitaryEmbedding K w) =
      unitaryFullQuotientRepresentation K w m := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  obtain ⟨P, rfl⟩ := contractionProjectionSurjective ℂ 1 m v
  rw [unitaryFullQuotientRepresentation_projection]
  change contractionProjection ℂ 1 m (compactUnitaryBidegree (m+1) (complexUnitaryEmbedding K w g) P) = _
  apply congrArg (contractionProjection ℂ 1 m)
  apply Subtype.ext
  have hA : archArgument (complexUnitaryEmbedding K w g) = unitaryArgument K w g := by
    change ((bc w.embedding g.val)⁻¹).val = w.embedding.mapMatrix (g⁻¹).val.val
    rw [← map_inv]
    rfl
  change matrixSubstitution (archArgument (complexUnitaryEmbedding K w g))
    (conjugateEntries (archArgument (complexUnitaryEmbedding K w g))) P.val =
      matrixSubstitution (unitaryArgument K w g) (conjugateEntries (unitaryArgument K w g)) P.val
  rw [hA]

/-- A scalar automorphic family in the compact archimedean type yields a vector
in the actual full-level polynomial space. -/
def polynomialLevelOfCompactFamily (w : InfinitePlace K) (m : ℕ)
    (F : archimedeanLevelFamilies (complexUnitaryEmbedding K w) finPtHom
      (compactUnitaryQuotient m) (finiteUnitaryStandardLevel K 3)) : polynomialLevelForms K w m := by
  have f := algebraicFormOfArchimedeanFamily (complexUnitaryEmbedding K w) finPtHom
    (compactUnitaryQuotient m) (finiteUnitaryStandardLevel K 3) F
  rw [compactUnitaryQuotient_comp] at f
  exact f

#print axioms complexUnitaryEmbedding
#print axioms compactUnitaryQuotient_comp
#print axioms polynomialLevelOfCompactFamily

end

end K124.UnitaryPolynomial
