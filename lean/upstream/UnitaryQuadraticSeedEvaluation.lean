import QuadraticNeighborRowCertificate
import UnitaryEvaluationSetupForms
import UnitaryNeighborPolynomialEvaluation

/-! Exact quadratic integer evaluation of a stored column at a Hecke neighbor. -/

namespace K124.UnitaryNeighbors

open Matrix MvPolynomial NumberField InfinitePlace UnitaryPolynomial
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem permutedPowers {A : Type*} [CommMonoid A]
    (x : Fin 3 → A) (d : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    (∏ i, x i ^ d (σ i)) = ∏ i, x (σ.symm i) ^ d i := by
  symm
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    Equiv.prod_comp σ.symm (fun i => x i ^ d (σ i))

/-- Applying a ring homomorphism to the six signed terms gives the evaluation
of the actual orbit polynomial. Inversion reindexes the coordinate permutations. -/
theorem map_directEval_eq_signedOrbitSeed {A : Type*} [CommRing A]
    (φ : A →+* ℂ) (r degree : ℕ) (seed : OrbitSeedData)
    (hseed : seed.allowed r degree)
    (x y : Fin 3 → A) :
    φ (QuadraticOrbitTraceRows.directEval x y seed.a seed.b) =
      MvPolynomial.eval (Sum.elim (φ ∘ x) (φ ∘ y))
        (signedOrbitBidegree r degree (seed.toSeed r degree hseed)).val.val := by
  unfold OrbitSeedData.toSeed
  rw [eval_signedOrbitSeed, QuadraticOrbitTraceRows.directEval_eq_sum_perm, map_sum]
  simp only [OrbitSeedData.exponent_inl, OrbitSeedData.exponent_inr]
  let inversion : Equiv.Perm (Fin 3) ≃ Equiv.Perm (Fin 3) :=
    ⟨Equiv.symm, Equiv.symm, fun σ => σ.symm_symm, fun σ => σ.symm_symm⟩
  let term (σ : Equiv.Perm (Fin 3)) : ℂ :=
    (∏ i, φ (x (σ i)) ^ seed.a i) * (∏ i, φ (y (σ i)) ^ seed.b i) -
      (∏ i, φ (x (σ i)) ^ seed.b i) * (∏ i, φ (y (σ i)) ^ seed.a i)
  calc
    _ = ∑ σ, term (inversion σ) := by
      apply Finset.sum_congr rfl
      intro σ _
      have hmonomial (z : Fin 3 → A) (a : Fin 3 → ℕ) :
          φ (QuadraticOrbitTraceRows.monomial z (fun i => a (σ i))) =
            ∏ i, (φ ∘ z) (σ.symm i) ^ a i := by
        simp only [QuadraticOrbitTraceRows.monomial, map_prod, map_pow]
        exact permutedPowers (φ ∘ z) a σ
      simp only [map_sub, map_mul, hmonomial x seed.a, hmonomial y seed.b,
        hmonomial x seed.b, hmonomial y seed.a, Function.comp_apply] <;> rfl
    _ = _ := Equiv.sum_comp inversion term

private theorem map_integralAction {b : ℤ} (φ : Coeff b →+* ℂ)
    (M : Numerator b) (x : Fin 3 → ℤ) :
    φ.mapMatrix M *ᵥ (fun i => (x i : ℂ)) =
      fun i => φ (QuadraticNeighborRowCertificate.act M x i) := by
  funext i
  let input : Fin 3 → Coeff b := fun j => (x j : Coeff b)
  have h := φ.map_mulVec M input i
  change φ ((M *ᵥ input) i) = (φ.mapMatrix M *ᵥ (φ ∘ input)) i at h
  have hinput : φ ∘ input = fun j => (x j : ℂ) := funext fun j => map_intCast φ (x j)
  rw [hinput] at h
  exact h.symm

/-- The quadratic integer formula evaluates the actual contraction class
at the numerator-scaled neighbor of an integral evaluation point. -/
theorem evaluate_storedSeed_neighbor {b : ℤ} {K : Type}
    [Field K] [NumberField K] [IsCMField K]
    (e : Coeff b ≃+* 𝓞 K)
    (he : ∀ a, coefficientEmbedding e (star a) = IsCMField.complexConj K (coefficientEmbedding e a))
    (w : InfinitePlace K) (q : ℕ) (hq : q ≠ 0)
    (r m : ℕ) (z : OrbitPointData) (hz : z.null)
    (M : Numerator b) (hM : scaledUnitary q M)
    (seed : OrbitSeedData) (hseed : seed.allowed r (m + 1)) :
    evaluateContractionQuotient m (neighborNumeratorPoint e he w q hq M hM (z.toPoint hz))
      (diagonalFullQuotientMap r m (signedOrbitClass r m (seed.toSeed r (m + 1) hseed)).val) =
        (w.embedding.comp (coefficientEmbedding e))
          (QuadraticNeighborRowCertificate.neighborValue M z.x z.y seed.a seed.b) := by
  let φ := w.embedding.comp (coefficientEmbedding e)
  let p := neighborNumeratorPoint e he w q hq M hM (z.toPoint hz)
  let v := (signedOrbitBidegree r (m + 1) (seed.toSeed r (m + 1) hseed)).val
  have hblocks : p.x = φ.mapMatrix M *ᵥ (fun i => (z.x i : ℂ)) ∧
      p.y = conjugateEntries (φ.mapMatrix M) *ᵥ (fun i => (z.y i : ℂ)) :=
    neighborNumeratorPoint_blocks e he w q hq M hM (z.toPoint hz)
  have hconjugate : φ.mapMatrix (QuadraticNeighborRowCertificate.barMatrix M) =
      conjugateEntries (φ.mapMatrix M) := by
    ext i j : 1
    change w.embedding (coefficientEmbedding e (star (M i j))) =
      star (w.embedding (coefficientEmbedding e (M i j)))
    rw [he]
    exact IsCMField.complexEmbedding_complexConj K w.embedding _
  have hx := hblocks.1.trans (map_integralAction φ M z.x)
  have hy : p.y = fun i => φ
      (QuadraticNeighborRowCertificate.act (QuadraticNeighborRowCertificate.barMatrix M) z.y i) := by
    rw [hblocks.2, ← hconjugate]
    exact map_integralAction φ _ z.y
  change evaluateContractionQuotient m p
    (contractionProjection ℂ 1 m ⟨v.val, diagonalBidegree_le_full r (m + 1) v.property⟩) = _
  rw [evaluateContractionQuotient_projection]
  change MvPolynomial.eval (Sum.elim p.x p.y)
    (signedOrbitBidegree r (m + 1) (seed.toSeed r (m + 1) hseed)).val.val = _
  rw [hx, hy]
  let x := QuadraticNeighborRowCertificate.act M z.x
  let y := QuadraticNeighborRowCertificate.act (QuadraticNeighborRowCertificate.barMatrix M) z.y
  change MvPolynomial.eval (Sum.elim (φ ∘ x) (φ ∘ y))
    (signedOrbitBidegree r (m + 1) (seed.toSeed r (m + 1) hseed)).val.val =
      φ (QuadraticOrbitTraceRows.directEval x y seed.a seed.b)
  exact (map_directEval_eq_signedOrbitSeed φ r (m + 1) seed hseed x y).symm

#print axioms map_directEval_eq_signedOrbitSeed
#print axioms evaluate_storedSeed_neighbor

end

end K124.UnitaryNeighbors
