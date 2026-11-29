import UnitaryFullPolynomialRepresentation
import UnitaryRightCosetHecke

/-! Evaluate the actual quotient coefficient vectors and their finite Hecke sums. -/

namespace K124.UnitaryPolynomial

open Matrix MvPolynomial NumberField InfinitePlace
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped BigOperators

noncomputable section

/-- The input vectors for evaluation satisfy the contraction relation. -/
structure ContractionPoint where
  x : Fin 3 → ℂ
  y : Fin 3 → ℂ
  contraction_zero : x ⬝ᵥ y = 0

private theorem eval_contraction (z : ContractionPoint) :
    aeval (Sum.elim z.x z.y) (contraction ℂ) = 0 := by
  calc
    aeval (Sum.elim z.x z.y) (contraction ℂ) = z.x ⬝ᵥ z.y := by
      simp [contraction, dotProduct, map_sum, map_mul]
    _ = _ := z.contraction_zero

/-- Evaluation on the null cone depends only on the polynomial quotient class. -/
def evaluateContractionQuotient (m : ℕ) (z : ContractionPoint) :
    fullContractionQuotient ℂ m →ₗ[ℂ] ℂ :=
  (LinearMap.range (contractionMap ℂ 1 m)).liftQ
    ((aeval (Sum.elim z.x z.y)).toLinearMap.comp (fullBidegree ℂ (m + 1)).subtype)
    (by
      rintro _ ⟨p, rfl⟩
      apply LinearMap.mem_ker.mpr
      change aeval (Sum.elim z.x z.y) (contraction ℂ * p.val) = 0
      rw [map_mul, eval_contraction, zero_mul])

theorem evaluateContractionQuotient_projection (m : ℕ) (z : ContractionPoint)
    (p : fullBidegree ℂ (m + 1)) :
    evaluateContractionQuotient m z (contractionProjection ℂ 1 m p) =
      MvPolynomial.eval (Sum.elim z.x z.y) p.val := rfl

/-- Scaling both blocks preserves the null cone. -/
def scaleContractionPoint (a : ℂ) (z : ContractionPoint) : ContractionPoint :=
  ⟨a • z.x, a • z.y, by rw [smul_dotProduct, dotProduct_smul, z.contraction_zero, smul_zero, smul_zero]⟩

private theorem eval_fullBidegree_scale (m : ℕ) (a : ℂ) (f : Variables → ℂ)
    (p : fullBidegree ℂ m) :
    MvPolynomial.eval (fun i => a * f i) p.val = a ^ (m + m) * MvPolynomial.eval f p.val := by
  rw [MvPolynomial.eval_eq' (fun i => a * f i), MvPolynomial.eval_eq' f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨h₁, h₂, _⟩ := (allowedExponent_iff 1 m d).1 (p.property (MvPolynomial.mem_support_iff.mp hd))
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.sum_sum_type, h₁, h₂]
  ring

/-- A common scaling of the two vectors produces the factor of twice the bidegree. -/
theorem evaluateContractionQuotient_scale (m : ℕ) (a : ℂ) (z : ContractionPoint)
    (p : fullContractionQuotient ℂ m) :
    evaluateContractionQuotient m (scaleContractionPoint a z) p =
      a ^ ((m + 1) + (m + 1)) * evaluateContractionQuotient m z p := by
  obtain ⟨q, rfl⟩ := (LinearMap.range_eq_top.mp
    (Submodule.range_mkQ (LinearMap.range (contractionMap ℂ 1 m)))) p
  rw [evaluateContractionQuotient_projection, evaluateContractionQuotient_projection]
  have hf : Sum.elim (scaleContractionPoint a z).x (scaleContractionPoint a z).y =
      fun i => a * Sum.elim z.x z.y i := by
    funext i
    cases i <;> rfl
  rw [hf, eval_fullBidegree_scale]

variable (K : Type) [Field K] [NumberField K] [IsCMField K]

/-- The unitary argument matrices send null-cone points to null-cone points. -/
def translateContractionPoint (w : InfinitePlace K) (g : UE K 3) (z : ContractionPoint) :
    ContractionPoint :=
  let A := unitaryArgument K w g
  ⟨A *ᵥ z.x, conjugateEntries A *ᵥ z.y, by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, unitaryArgument_transpose_mul K w g,
      Matrix.vecMul_one, z.contraction_zero]⟩

theorem evaluate_unitaryFullQuotientRepresentation (w : InfinitePlace K) (m : ℕ) (g : UE K 3)
    (z : ContractionPoint) (p : fullContractionQuotient ℂ m) :
    evaluateContractionQuotient m z (unitaryFullQuotientRepresentation K w m g p) =
      evaluateContractionQuotient m (translateContractionPoint K w g z) p := by
  obtain ⟨q, rfl⟩ := (LinearMap.range_eq_top.mp
    (Submodule.range_mkQ (LinearMap.range (contractionMap ℂ 1 m)))) p
  rw [unitaryFullQuotientRepresentation_projection, evaluateContractionQuotient_projection,
    evaluateContractionQuotient_projection]
  exact eval_unitaryBidegreeRepresentation K w (m + 1) g z.x z.y q

/-- Each term in the finite-coset Hecke sum evaluates at the transformed null-cone point. -/
theorem evaluate_polynomialRightCosetHecke (w : InfinitePlace K) (m : ℕ) {I : Type} [Fintype I]
    (rep : I → finU K 3) (perm : finiteUnitaryStandardLevel K 3 → Equiv.Perm I)
    (factor : finiteUnitaryStandardLevel K 3 → I → finiteUnitaryStandardLevel K 3)
    (hPerm : ∀ (l : finiteUnitaryStandardLevel K 3) (i : I),
      (l : finU K 3) * rep i = rep (perm l i) * (factor l i : finU K 3))
    (γ : I → UE K 3) (k : I → finU K 3) (hk : ∀ i, k i ∈ finiteUnitaryStandardLevel K 3)
    (hFactor : ∀ i, rep i = finPtHom (γ i) * k i)
    (f : eqvM finPtHom (unitaryFullQuotientRepresentation K w m) (finiteUnitaryStandardLevel K 3))
    (z : ContractionPoint) :
    evaluateContractionQuotient m z ((rightCosetHecke finPtHom
      (unitaryFullQuotientRepresentation K w m) (finiteUnitaryStandardLevel K 3)
      rep perm factor hPerm f).val 1) =
      ∑ i, evaluateContractionQuotient m (translateContractionPoint K w (γ i) z) (f.val 1) := by
  rw [rightCosetHeckeEvalOne _ _ _ _ _ _ _ γ k hk hFactor, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact evaluate_unitaryFullQuotientRepresentation K w m (γ i) z (f.val 1)

#print axioms evaluateContractionQuotient_projection
#print axioms evaluateContractionQuotient_scale
#print axioms evaluate_unitaryFullQuotientRepresentation
#print axioms evaluate_polynomialRightCosetHecke

end

end K124.UnitaryPolynomial
