import UnitaryDiagonalPolynomials
import UnitaryBidegreeSymmetries
import Mathlib.Data.Matrix.Mul

/-! Matrix substitution on the two blocks of variables in the polynomial model. -/

namespace K124.UnitaryPolynomial

open Matrix MvPolynomial
open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F]

abbrev CoordinateMatrix (F : Type*) := Matrix (Fin 3) (Fin 3) F

private def rowForm (A : CoordinateMatrix F) (v : Fin 3 → Variables) (i : Fin 3) :
    MvPolynomial Variables F :=
  ((C : F →+* MvPolynomial Variables F).mapMatrix A *ᵥ (fun j => X (v j))) i

/-- Substitution by `A x` and `B y` on the two blocks, respectively. -/
def matrixSubstitution (A B : CoordinateMatrix F) :
    MvPolynomial Variables F →ₐ[F] MvPolynomial Variables F :=
  aeval (Sum.elim (rowForm A Sum.inl) (rowForm B Sum.inr))

@[simp] private theorem matrixSubstitution_X_left (A B : CoordinateMatrix F) (i : Fin 3) :
    matrixSubstitution A B (X (.inl i)) = rowForm A Sum.inl i := by
  simp [matrixSubstitution]

@[simp] private theorem matrixSubstitution_X_right (A B : CoordinateMatrix F) (i : Fin 3) :
    matrixSubstitution A B (X (.inr i)) = rowForm B Sum.inr i := by
  simp [matrixSubstitution]

private theorem apply_rowForm
    (T : MvPolynomial Variables F →ₐ[F] MvPolynomial Variables F) (A D : CoordinateMatrix F)
    (v : Fin 3 → Variables) (h : ∀ j, T (X (v j)) = rowForm A v j) (i : Fin 3) :
    T (rowForm D v i) = rowForm (D * A) v i := by
  let c : F →+* MvPolynomial Variables F := C
  have hmat : (c.mapMatrix D).map T.toRingHom = c.mapMatrix D := by
    apply Matrix.ext
    intro j k
    change T (C (D j k)) = C (D j k)
    rw [algHom_C, MvPolynomial.algebraMap_eq]
  have hx : T.toRingHom ∘ (fun j => X (v j)) = c.mapMatrix A *ᵥ (fun j => X (v j)) :=
    funext h
  change T ((c.mapMatrix D *ᵥ (fun j => X (v j))) i) = _
  calc
    _ = (((c.mapMatrix D).map T.toRingHom) *ᵥ (T.toRingHom ∘ (fun j => X (v j)))) i :=
      T.toRingHom.map_mulVec _ _ _
    _ = rowForm (D * A) v i := by
      rw [hmat, hx, Matrix.mulVec_mulVec, ← map_mul]
      rfl

theorem matrixSubstitution_one : matrixSubstitution (1 : CoordinateMatrix F) 1 = AlgHom.id F _ := by
  have hOne : (C : F →+* MvPolynomial Variables F).mapMatrix (1 : CoordinateMatrix F) = 1 :=
    map_one (C : F →+* MvPolynomial Variables F).mapMatrix
  apply MvPolynomial.algHom_ext
  intro v
  cases v <;> simp only [matrixSubstitution_X_left, matrixSubstitution_X_right, rowForm, hOne,
    Matrix.one_mulVec, AlgHom.id_apply]

/-- Composition acts on the arguments of a polynomial in the opposite order. -/
theorem matrixSubstitution_comp (A B D E : CoordinateMatrix F) :
    (matrixSubstitution A B).comp (matrixSubstitution D E) = matrixSubstitution (D * A) (E * B) := by
  apply MvPolynomial.algHom_ext
  intro v
  cases v with
  | inl i =>
    simp only [AlgHom.comp_apply, matrixSubstitution_X_left]
    exact apply_rowForm (matrixSubstitution A B) A D Sum.inl (matrixSubstitution_X_left A B) i
  | inr i =>
    simp only [AlgHom.comp_apply, matrixSubstitution_X_right]
    exact apply_rowForm (matrixSubstitution A B) B E Sum.inr (matrixSubstitution_X_right A B) i

private theorem preserves_weight_of_variable_images {M : Type*} [AddCommMonoid M]
    (T : MvPolynomial Variables F →ₐ[F] MvPolynomial Variables F) (w : Variables → M)
    (h : ∀ i, (T (X i)).IsWeightedHomogeneous w (w i))
    (p : MvPolynomial Variables F) (n : M) (hp : p.IsWeightedHomogeneous w n) :
    (T p).IsWeightedHomogeneous w n := by
  have hpw (i : Variables) (k : ℕ) : ((T (X i)) ^ k).IsWeightedHomogeneous w (k • w i) := by
    induction k with
    | zero => simpa only [pow_zero, zero_nsmul] using isWeightedHomogeneous_one F w
    | succ k ih => simpa only [pow_succ, succ_nsmul] using ih.mul (h i)
  have hm (a : F) (d : Exponent) : (T (monomial d a)).IsWeightedHomogeneous w (Finsupp.weight w d) := by
    induction d using Finsupp.induction with
    | zero =>
      rw [monomial_zero', algHom_C, MvPolynomial.algebraMap_eq, map_zero]
      exact isWeightedHomogeneous_C w a
    | single_add i k d _ _ ih =>
      rw [monomial_single_add, map_mul, map_pow, map_add, Finsupp.weight_single]
      exact (hpw i k).mul ih
  rw [p.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  have heq := hp (MvPolynomial.mem_support_iff.mp hd)
  exact heq ▸ hm _ d

private theorem rowForm_preserves_weight (A : CoordinateMatrix F) (v : Fin 3 → Variables)
    (i : Fin 3) (h : ∀ j, variableWeight 1 (v j) = variableWeight 1 (v i)) :
    (rowForm A v i).IsWeightedHomogeneous (variableWeight 1) (variableWeight 1 (v i)) := by
  change (∑ j, C (A i j) * X (v j)).IsWeightedHomogeneous (variableWeight 1) (variableWeight 1 (v i))
  apply IsWeightedHomogeneous.sum
  intro j _
  simpa only [zero_add, h j] using
    (isWeightedHomogeneous_C (variableWeight 1) (A i j)).mul
      (isWeightedHomogeneous_X (R := F) (variableWeight 1) (v j))

theorem matrixSubstitution_mem_fullBidegree (A B : CoordinateMatrix F) (m : ℕ)
    (p : fullBidegree F m) : matrixSubstitution A B p.val ∈ fullBidegree F m := by
  apply preserves_weight_of_variable_images _ (variableWeight 1) _ _ _ p.property
  intro v
  cases v with
  | inl i =>
    rw [matrixSubstitution_X_left]
    exact rowForm_preserves_weight A Sum.inl i (fun j => Prod.ext rfl (Subsingleton.elim _ _))
  | inr i =>
    rw [matrixSubstitution_X_right]
    exact rowForm_preserves_weight B Sum.inr i (fun j => Prod.ext rfl (Subsingleton.elim _ _))

theorem matrixSubstitution_contraction (A B : CoordinateMatrix F) (h : Aᵀ * B = 1) :
    matrixSubstitution A B (contraction F) = contraction F := by
  let c : F →+* MvPolynomial Variables F := C
  let X₁ : Fin 3 → MvPolynomial Variables F := fun i => X (.inl i)
  let X₂ : Fin 3 → MvPolynomial Variables F := fun i => X (.inr i)
  have hab : (c.mapMatrix A)ᵀ * c.mapMatrix B = 1 := by
    change c.mapMatrix Aᵀ * c.mapMatrix B = 1
    rw [← map_mul, h, map_one]
  unfold contraction
  rw [map_sum]
  simp only [map_mul, matrixSubstitution_X_left, matrixSubstitution_X_right]
  change (c.mapMatrix A *ᵥ X₁) ⬝ᵥ (c.mapMatrix B *ᵥ X₂) = X₁ ⬝ᵥ X₂
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hab, Matrix.vecMul_one]

private theorem sparse_rowForm (A : CoordinateMatrix F) (v : Fin 3 → Variables) (i k : Fin 3)
    (a : F) (h : ∀ j, A i j = if j = k then a else 0) : rowForm A v i = C a * X (v k) := by
  change (∑ j, C (A i j) * X (v j)) = _
  rw [Finset.sum_eq_single k]
  · simp [h k]
  · intro j _ hj
    simp [h j, hj]
  · simp

/-- Sparse rows give a variable scaling followed by a coordinate permutation. -/
theorem matrixSubstitution_monomialMatrix (A B : CoordinateMatrix F) (σ : Equiv.Perm (Fin 3))
    (u : Fin 3 → Fˣ)
    (hA : ∀ i j, A i j = if j = σ i then ↑(u i) else 0)
    (hB : ∀ i j, B i j = if j = σ i then ↑((u i)⁻¹) else 0) :
    matrixSubstitution A B = (rename (coordinatePerm σ)).comp (diagonalScale u) := by
  apply MvPolynomial.algHom_ext
  intro v
  cases v with
  | inl i =>
    rw [matrixSubstitution_X_left, sparse_rowForm A Sum.inl i (σ i) _ (hA i)]
    simp [scaleVariables, diagonalFactors, MvPolynomial.algebraMap_eq]
  | inr i =>
    rw [matrixSubstitution_X_right, sparse_rowForm B Sum.inr i (σ i) _ (hB i)]
    simp [scaleVariables, diagonalFactors, MvPolynomial.algebraMap_eq]

theorem matrixSubstitution_exchange (A B : CoordinateMatrix F) :
    (rename variableExchange).comp (matrixSubstitution A B) =
      (matrixSubstitution B A).comp (rename variableExchange) := by
  apply MvPolynomial.algHom_ext
  intro v
  cases v <;>
    simp [rowForm, Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- Evaluating a substituted polynomial agrees with the usual substitution
on the two point vectors. -/
theorem eval_matrixSubstitution (A B : CoordinateMatrix F) (x y : Fin 3 → F)
    (p : MvPolynomial Variables F) :
    MvPolynomial.eval (Sum.elim x y) (matrixSubstitution A B p) =
      MvPolynomial.eval (Sum.elim (A *ᵥ x) (B *ᵥ y)) p := by
  change aeval (Sum.elim x y) (matrixSubstitution A B p) =
    aeval (Sum.elim (A *ᵥ x) (B *ᵥ y)) p
  have he : (aeval (Sum.elim x y)).comp (matrixSubstitution A B) =
      aeval (Sum.elim (A *ᵥ x) (B *ᵥ y)) := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v <;> simp [rowForm, Matrix.mulVec, dotProduct, map_sum, map_mul]
  exact congrArg (fun T : MvPolynomial Variables F →ₐ[F] F => T p) he

#print axioms matrixSubstitution_comp
#print axioms matrixSubstitution_mem_fullBidegree
#print axioms matrixSubstitution_contraction
#print axioms matrixSubstitution_monomialMatrix
#print axioms matrixSubstitution_exchange
#print axioms eval_matrixSubstitution

end

end K124.UnitaryPolynomial
