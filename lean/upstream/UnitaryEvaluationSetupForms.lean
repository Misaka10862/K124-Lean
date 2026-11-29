import UnitaryEvaluationSetup
import UnitaryOrbitSeeds
import UnitaryPolynomialHeckeEvaluation
import UnitaryNegativeFormsDimension
import HeckeEvaluationCoordinates

/-! Identify the exact integer setup evaluation with evaluation of actual forms. -/

namespace K124.UnitaryPolynomial

open NumberField InfinitePlace Matrix MvPolynomial Module
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

def OrbitSeedData.exponent (a : OrbitSeedData) : Exponent :=
  Finsupp.equivFunOnFinite.symm (Sum.elim a.a a.b)

@[simp] theorem OrbitSeedData.exponent_inl (a : OrbitSeedData) (i : Fin 3) :
    a.exponent (.inl i) = a.a i := by simp [OrbitSeedData.exponent]

@[simp] theorem OrbitSeedData.exponent_inr (a : OrbitSeedData) (i : Fin 3) :
    a.exponent (.inr i) = a.b i := by simp [OrbitSeedData.exponent]

def OrbitSeedData.toSeed (r degree : ℕ) (a : OrbitSeedData) (h : a.allowed r degree) :
    diagonalBidegree ℂ r degree :=
  orbitSeed r degree a.exponent <| (allowedExponent_iff r degree a.exponent).2 <| by
    simp only [OrbitSeedData.exponent_inl, OrbitSeedData.exponent_inr]
    exact ⟨h.1, h.2.1, fun i => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (h.2.2 i)⟩

def OrbitPointData.toPoint (z : OrbitPointData) (h : z.null) : ContractionPoint :=
  ⟨fun i => (z.x i : ℂ), fun i => (z.y i : ℂ), by
    change (∑ i, (z.x i : ℂ) * (z.y i : ℂ)) = 0
    exact_mod_cast h⟩

namespace OrbitEvaluationSetup

private theorem monomialValue_permute (x : Fin 3 → ℂ) (a : Fin 3 → ℕ)
    (σ : Equiv.Perm (Fin 3)) : monomialValue x (a ∘ σ) = ∏ i, x (σ.symm i) ^ a i := by
  rw [monomialValue_eq_prod]
  symm
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    Equiv.prod_comp σ.symm (fun i => x i ^ a (σ i))

private theorem cast_monomialValue (x : Fin 3 → ℤ) (a : Fin 3 → ℕ) :
    (monomialValue (R := ℤ) x a : ℂ) = monomialValue (fun i => (x i : ℂ)) a := by
  change Int.castRingHom ℂ (monomialValue x a) = _
  simp only [monomialValue, map_mul, map_pow] <;> rfl

private theorem cast_exactSeedEntry (z : OrbitPointData) (a : OrbitSeedData) :
    (exactSeedEntry z a : ℂ) = ∑ σ : Equiv.Perm (Fin 3),
      ((∏ i : Fin 3, (z.x (σ i) : ℂ) ^ a.a i) * (∏ i : Fin 3, (z.y (σ i) : ℂ) ^ a.b i) -
        (∏ i : Fin 3, (z.x (σ i) : ℂ) ^ a.b i) * (∏ i : Fin 3, (z.y (σ i) : ℂ) ^ a.a i)) := by
  let inv : Equiv.Perm (Fin 3) ≃ Equiv.Perm (Fin 3) :=
    ⟨Equiv.symm, Equiv.symm, fun σ => σ.symm_symm, fun σ => σ.symm_symm⟩
  let e : Fin 6 ≃ Equiv.Perm (Fin 3) := setupPermutationEquiv.trans inv
  rw [← Equiv.sum_comp e]
  change Int.castRingHom ℂ (exactSeedEntry z a) = _
  simp only [exactSeedEntry, map_sum, map_sub, map_mul]
  apply Finset.sum_congr rfl
  intro k _
  change ((monomialValue z.x (a.a ∘ setupPermutation k) : ℤ) : ℂ) *
      ((monomialValue z.y (a.b ∘ setupPermutation k) : ℤ) : ℂ) -
    ((monomialValue z.x (a.b ∘ setupPermutation k) : ℤ) : ℂ) *
      ((monomialValue z.y (a.a ∘ setupPermutation k) : ℤ) : ℂ) = _
  simp only [cast_monomialValue, monomialValue_permute] <;> rfl

/-- The integer setup entry evaluates the actual signed orbit quotient class. -/
theorem evaluate_storedSeed (r m : ℕ) (z : OrbitPointData) (hz : z.null)
    (a : OrbitSeedData) (ha : a.allowed r (m + 1)) :
    evaluateContractionQuotient m (z.toPoint hz)
      (diagonalFullQuotientMap r m (signedOrbitClass r m (a.toSeed r (m + 1) ha)).val) =
      (exactSeedEntry z a : ℂ) := by
  let v := (signedOrbitBidegree r (m + 1) (a.toSeed r (m + 1) ha)).val
  change evaluateContractionQuotient m (z.toPoint hz)
    (contractionProjection ℂ 1 m ⟨v.val, diagonalBidegree_le_full r (m + 1) v.property⟩) = _
  rw [evaluateContractionQuotient_projection]
  change MvPolynomial.eval (Sum.elim (fun i => (z.x i : ℂ)) (fun i => (z.y i : ℂ)))
    (signedOrbitBidegree r (m + 1) (orbitSeed r (m + 1) a.exponent _)).val.val = _
  rw [eval_signedOrbitSeed, cast_exactSeedEntry] <;>
    simp only [OrbitSeedData.exponent_inl, OrbitSeedData.exponent_inr]

variable (K : Type) [Field K] [NumberField K] [IsCMField K]
variable (w : {v : InfinitePlace K // IsComplex v}) {n : ℕ} (s : OrbitEvaluationSetup n)
variable (m : ℕ)
variable (hClass : Subsingleton (DoubleCoset.Quotient (ratFinU K 3 : Set (finU K 3))
  (finiteUnitaryStandardLevel K 3)))

/-- Evaluate the value at the standard lattice at all stored contraction points. -/
def formEvaluation (hp : s.pointsNull) : negativePolynomialLevelForms K w.val m →ₗ[ℂ] (Fin n → ℂ) where
  toFun f i := evaluateContractionQuotient m ((s.points i).toPoint (hp i)) (f.val.val 1)
  map_add' f g := by
    funext i
    change evaluateContractionQuotient m ((s.points i).toPoint (hp i)) (f.val.val 1 + g.val.val 1) = _
    rw [map_add] <;> rfl
  map_smul' c f := by
    funext i
    change evaluateContractionQuotient m ((s.points i).toPoint (hp i)) (c • f.val.val 1) = _
    rw [map_smul] <;> rfl

variable {r : ℕ} [NeZero r] (hTwo : finrank ℚ K = 2) (hRoots : NormOneRootsMatch K w.val r)
variable (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ r)

include hClass hTwo hRoots ζ hζ in
/-- The actual form realizing the signed orbit class of a stored seed. -/
def seedForm (ha : s.seedsAllowed r (m + 1)) (j : Fin n) : negativePolynomialLevelForms K w.val m :=
  (negativePolynomialLevelEvaluation K w m hClass).symm
    (stabilizerNegativeQuotientEquiv (K := K) (hTwo := hTwo) (w := w) (hRoots := hRoots)
      (ζ := ζ) (hζ := hζ) m
      (signedOrbitClass r m ((s.seeds j).toSeed r (m + 1) (ha j))))

theorem seedForm_standardValue (ha : s.seedsAllowed r (m + 1)) (j : Fin n) :
    (s.seedForm K w m hClass hTwo hRoots ζ hζ ha j).val.val 1 =
      diagonalFullQuotientMap r m (signedOrbitClass r m ((s.seeds j).toSeed r (m + 1) (ha j))).val := by
  rw [← negativePolynomialLevelEvaluation_apply K w m hClass]
  unfold seedForm
  rw [LinearEquiv.apply_symm_apply] <;> rfl

/-- The stored exact matrix is the evaluation matrix on actual adelic forms. -/
theorem storedMatrix_formEvaluation (A : Matrix (Fin n) (Fin n) ℤ)
    (hp : s.pointsNull) (ha : s.seedsAllowed r (m + 1))
    (ht : s.termsMatch) (hA : s.rowsMatch A) :
    A.map (Int.castRingHom ℂ) = HeckeEvaluationCoordinates.evaluationMatrix
      (s.formEvaluation K w m hp) (s.seedForm K w m hClass hTwo hRoots ζ hζ ha) := by
  ext i j : 1
  change (A i j : ℂ) = evaluateContractionQuotient m ((s.points i).toPoint (hp i))
    ((s.seedForm K w m hClass hTwo hRoots ζ hζ ha j).val.val 1)
  rw [s.storedMatrix_entry A ht hA i j, s.seedForm_standardValue K w m hClass hTwo hRoots ζ hζ ha j,
    evaluate_storedSeed]

end OrbitEvaluationSetup

#print axioms OrbitEvaluationSetup.evaluate_storedSeed
#print axioms OrbitEvaluationSetup.seedForm_standardValue
#print axioms OrbitEvaluationSetup.storedMatrix_formEvaluation

end

end K124.UnitaryPolynomial
