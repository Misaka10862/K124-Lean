import UnitaryCompactArchimedeanType
import UnitaryPolynomialHeckeEvaluation

/-! The complexification and the weight vector for the actual coefficient module. -/

namespace K124.UnitaryPolynomial

open Matrix MvPolynomial Formalism.UG
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open private matrixSubstitutionLinear from UnitaryFullPolynomialRepresentation
open private matrixSubstitution_X_left matrixSubstitution_X_right sparse_rowForm from UnitaryMatrixPolynomials
open private contractionProjectionSurjective from UnitaryPolynomialQuotient
open private archArgument archArgument_transpose compactUnitaryBidegree from UnitaryCompactArchimedeanType

private abbrev GL3 := GL (Fin 3) ℂ
private abbrev leftArgument (g : GL3) : CoordinateMatrix ℂ := (g⁻¹).val
private abbrev rightArgument (g : GL3) : CoordinateMatrix ℂ := g.valᵀ

private theorem arguments_preserve_contraction (g : GL3) :
    (leftArgument g)ᵀ * rightArgument g = 1 := by
  change ((g⁻¹).val)ᵀ * g.valᵀ = 1
  rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.transpose_one]

private def glThreeBidegree (m : ℕ) :
    Representation ℂ GL3 (fullBidegree ℂ m) where
  toFun g := matrixSubstitutionLinear (leftArgument g) (rightArgument g) m
  map_one' := by
    apply LinearMap.ext
    intro P
    apply Subtype.ext
    change matrixSubstitution (leftArgument 1) (rightArgument 1) P.val = P.val
    rw [show leftArgument 1 = 1 by
        change ((1 : GL3)⁻¹).val = 1
        rw [inv_one, Units.val_one],
      show rightArgument 1 = 1 by exact Matrix.transpose_one,
      matrixSubstitution_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro P
    apply Subtype.ext
    change matrixSubstitution (leftArgument (g * h)) (rightArgument (g * h)) P.val =
      matrixSubstitution (leftArgument g) (rightArgument g)
        (matrixSubstitution (leftArgument h) (rightArgument h) P.val)
    have hA : leftArgument (g * h) = leftArgument h * leftArgument g := by
      change ((g * h)⁻¹).val = (h⁻¹).val * (g⁻¹).val
      rw [_root_.mul_inv_rev, Units.val_mul]
    have hB : rightArgument (g * h) = rightArgument h * rightArgument g :=
      Matrix.transpose_mul g.val h.val
    rw [hA, hB]
    exact (congrArg (fun T : MvPolynomial Variables ℂ →ₐ[ℂ] MvPolynomial Variables ℂ ↦ T P.val)
      (matrixSubstitution_comp (leftArgument g) (rightArgument g)
        (leftArgument h) (rightArgument h))).symm

/-- The vector and covector substitution action extends to the complex group. -/
def glThreePolynomialQuotient (m : ℕ) :
    Representation ℂ GL3 (fullContractionQuotient ℂ m) :=
  (glThreeBidegree (m + 1)).quotient (LinearMap.range (contractionMap ℂ 1 m)) (by
    intro g P hP
    obtain ⟨Q, rfl⟩ := hP
    refine ⟨glThreeBidegree m g Q, Subtype.ext ?_⟩
    change contraction ℂ * matrixSubstitution (leftArgument g) (rightArgument g) Q.val =
      matrixSubstitution (leftArgument g) (rightArgument g) (contraction ℂ * Q.val)
    rw [map_mul, matrixSubstitution_contraction _ _ (arguments_preserve_contraction g)])

/-- Restricting the complexified action recovers the compact coefficient action. -/
theorem glThreePolynomialQuotient_comp (m : ℕ) :
    (glThreePolynomialQuotient m).comp (CompactUnitaryThree.subtype) = compactUnitaryQuotient m := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  obtain ⟨P, rfl⟩ := contractionProjectionSurjective ℂ 1 m v
  change contractionProjection ℂ 1 m (glThreeBidegree (m + 1) g.val P) =
    contractionProjection ℂ 1 m (compactUnitaryBidegree (m + 1) g P)
  apply congrArg (contractionProjection ℂ 1 m)
  apply Subtype.ext
  have ha : leftArgument g.val = archArgument g := rfl
  have hb : conjugateEntries (archArgument g) = rightArgument g.val := by
    calc
      _ = g.val.valᵀ * ((archArgument g)ᵀ * conjugateEntries (archArgument g)) := by
        rw [← Matrix.mul_assoc, ← Matrix.transpose_mul]
        change _ = (((g⁻¹).val).val * g.val.val)ᵀ * _
        change _ = ((g.val⁻¹).val * g.val.val)ᵀ * _
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mul]
      _ = _ := by rw [archArgument_transpose, Matrix.mul_one]
  change matrixSubstitution (leftArgument g.val) (rightArgument g.val) P.val =
    matrixSubstitution (archArgument g) (conjugateEntries (archArgument g)) P.val
  rw [ha, hb]

private def weightVectorPolynomial (m : ℕ) : fullBidegree ℂ (m + 1) := by
  let d : Exponent := Finsupp.single (Sum.inl (2 : Fin 3)) (m + 1) +
    Finsupp.single (Sum.inr (0 : Fin 3)) (m + 1)
  refine ⟨monomial d 1, fun a ha ↦ ?_⟩
  have heq : a = d := by
    by_contra hne
    exact ha (by simp [coeff_monomial, Ne.symm hne])
  rw [heq, allowedExponent_iff]
  exact ⟨by simp [d, Fin.sum_univ_three, Finsupp.single_apply],
    by simp [d, Fin.sum_univ_three, Finsupp.single_apply], fun _ ↦ Subsingleton.elim _ _⟩

private theorem weightVectorPolynomial_val (m : ℕ) :
    (weightVectorPolynomial m).val =
      (X (Sum.inl (2 : Fin 3))) ^ (m + 1) * (X (Sum.inr (0 : Fin 3))) ^ (m + 1) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul] <;> rfl

private theorem weightVectorPolynomial_substitute (m : ℕ) (A B : CoordinateMatrix ℂ)
    (hA₀ : A 2 0 = 0) (hA₁ : A 2 1 = 0) (hB₁ : B 0 1 = 0) (hB₂ : B 0 2 = 0) :
    matrixSubstitution A B (weightVectorPolynomial m).val =
      ((A 2 2 * B 0 0) ^ (m + 1)) • (weightVectorPolynomial m).val := by
  have hX : matrixSubstitution A B (X (Sum.inl 2)) = C (A 2 2) * X (Sum.inl 2) := by
    rw [matrixSubstitution_X_left]
    apply sparse_rowForm
    intro j
    fin_cases j
    · exact hA₀
    · exact hA₁
    · rfl
  have hY : matrixSubstitution A B (X (Sum.inr 0)) = C (B 0 0) * X (Sum.inr 0) := by
    rw [matrixSubstitution_X_right]
    apply sparse_rowForm
    intro j
    fin_cases j
    · rfl
    · exact hB₁
    · exact hB₂
  let k := m + 1
  let x : MvPolynomial Variables ℂ := X (Sum.inl 2)
  let y : MvPolynomial Variables ℂ := X (Sum.inr 0)
  let a := A 2 2
  let b := B 0 0
  rw [weightVectorPolynomial_val, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  change matrixSubstitution A B (x ^ k * y ^ k) = C ((a * b) ^ k) * (x ^ k * y ^ k)
  change matrixSubstitution A B x = C a * x at hX
  change matrixSubstitution A B y = C b * y at hY
  have hC : (C ((a * b) ^ k) : MvPolynomial Variables ℂ) = (C a) ^ k * (C b) ^ k := by
    simp only [mul_pow, map_mul, map_pow]
  calc
    _ = (C a * x) ^ k * (C b * y) ^ k := by simp only [map_mul, map_pow, hX, hY]
    _ = ((C a) ^ k * x ^ k) * ((C b) ^ k * y ^ k) := by simp only [mul_pow]
    _ = _ := by rw [hC]; exact mul_mul_mul_comm _ _ _ _

/-- The extremal monomial class for the upper Borel, with Borel weight
given by the first diagonal times the inverse of the third diagonal. -/
def glThreeWeightVector (m : ℕ) : fullContractionQuotient ℂ m :=
  contractionProjection ℂ 1 m (weightVectorPolynomial m)

theorem glThreeWeightVector_ne_zero (m : ℕ) : glThreeWeightVector m ≠ 0 := by
  let z : ContractionPoint := ⟨![0, 0, 1], ![1, 0, 0], by
    simp [dotProduct, Fin.sum_univ_three]⟩
  have heval : evaluateContractionQuotient m z (glThreeWeightVector m) = 1 := by
    rw [glThreeWeightVector, evaluateContractionQuotient_projection, weightVectorPolynomial_val]
    simp [z]
  intro h
  rw [h, map_zero] at heval
  exact zero_ne_one heval

theorem glThreeWeightVector_upper (m : ℕ) (g : GL3)
    (hx₀ : (leftArgument g) 2 0 = 0) (hx₁ : (leftArgument g) 2 1 = 0)
    (hy₁ : g.val 1 0 = 0) (hy₂ : g.val 2 0 = 0) :
    glThreePolynomialQuotient m g (glThreeWeightVector m) =
      (((leftArgument g) 2 2 * g.val 0 0) ^ (m + 1)) • glThreeWeightVector m := by
  change contractionProjection ℂ 1 m (glThreeBidegree (m + 1) g (weightVectorPolynomial m)) =
    ((leftArgument g 2 2 * rightArgument g 0 0) ^ (m + 1)) •
      contractionProjection ℂ 1 m (weightVectorPolynomial m)
  rw [← map_smul]
  apply congrArg (contractionProjection ℂ 1 m)
  apply Subtype.ext
  exact weightVectorPolynomial_substitute m (leftArgument g) (rightArgument g) hx₀ hx₁ hy₁ hy₂

#print axioms glThreePolynomialQuotient_comp
#print axioms glThreeWeightVector_ne_zero
#print axioms glThreeWeightVector_upper

end

end K124.UnitaryPolynomial
