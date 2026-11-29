import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FinCases

/-! Bidegree and diagonal weights in the actual multivariate polynomial ring. -/

namespace K124.UnitaryPolynomial

open MvPolynomial Finsupp
open scoped BigOperators

noncomputable section

abbrev Variables := Fin 3 ⊕ Fin 3
abbrev Exponent := Variables →₀ ℕ
abbrev Grade (r : ℕ) := (ℕ × ℕ) × (Fin 3 → ZMod r)

/-- The character supported in a single diagonal coordinate. -/
def indicator (r : ℕ) (i : Fin 3) : Fin 3 → ZMod r :=
  fun j => if j = i then 1 else 0

/-- The two degrees and the three characters of the diagonal unit subgroup. -/
def variableWeight (r : ℕ) : Variables → Grade r
  | .inl i => ((1, 0), indicator r i)
  | .inr i => ((0, 1), -indicator r i)

/-- The grading records the two total degrees and the signed exponent differences. -/
theorem weightComponents (r : ℕ) (d : Exponent) :
    Finsupp.weight (variableWeight r) d =
      ((∑ i : Fin 3, d (.inl i), ∑ i : Fin 3, d (.inr i)),
        fun i => (d (.inl i) : ZMod r) - (d (.inr i) : ZMod r)) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type]
  apply Prod.ext
  · apply Prod.ext
    · simp [variableWeight, Fin.sum_univ_three]
    · simp [variableWeight, Fin.sum_univ_three]
  · funext i
    fin_cases i <;> simp [variableWeight, indicator, Fin.sum_univ_three, nsmul_eq_mul,
      sub_eq_add_neg]

/-- An allowed monomial has bidegree `(m,m)` and trivial diagonal weight. -/
theorem allowedExponent_iff (r m : ℕ) (d : Exponent) :
    Finsupp.weight (variableWeight r) d = ((m, m), 0) ↔
      (∑ i : Fin 3, d (.inl i)) = m ∧ (∑ i : Fin 3, d (.inr i)) = m ∧
        ∀ i : Fin 3, (d (.inl i) : ZMod r) = (d (.inr i) : ZMod r) := by
  rw [weightComponents]
  constructor
  · intro h
    refine ⟨congrArg (fun x : Grade r => x.1.1) h, congrArg (fun x : Grade r => x.1.2) h, ?_⟩
    intro i
    exact sub_eq_zero.mp (congrArg (fun x : Grade r => x.2 i) h)
  · rintro ⟨hl, hr, h⟩
    apply Prod.ext (Prod.ext hl hr)
    funext i
    exact sub_eq_zero.mpr (h i)

/-- The diagonally invariant bidegree submodule expressed by its monomial weights. -/
abbrev diagonalBidegree (F : Type*) [CommRing F] (r m : ℕ) :
    Submodule F (MvPolynomial Variables F) :=
  weightedHomogeneousSubmodule F (variableWeight r) ((m, m), 0)

private theorem ordinaryWeightOfBidegree (r m : ℕ) (d : Exponent)
    (h : Finsupp.weight (variableWeight r) d = ((m, m), 0)) :
    Finsupp.weight (fun _ : Variables => (1 : ℕ)) d = m + m := by
  obtain ⟨hl, hr, _⟩ := (allowedExponent_iff r m d).1 h
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type]
  simpa [nsmul_eq_mul] using congrArg₂ (· + ·) hl hr

/-- The admissible monomial exponents form a finite set. -/
theorem finiteAllowedExponents (r m : ℕ) :
    Set.Finite {d : Exponent | Finsupp.weight (variableWeight r) d = ((m, m), 0)} :=
  (Finsupp.finite_of_nat_weight_eq (fun _ : Variables => (1 : ℕ))
    (fun _ => one_ne_zero) (m + m)).subset (fun d h => ordinaryWeightOfBidegree r m d h)

open AddMonoidAlgebra in
/-- The admissible monomials give a basis of the actual submodule. -/
def diagonalBidegreeBasis (F : Type*) [CommRing F] (r m : ℕ) :
    Module.Basis {d : Exponent // Finsupp.weight (variableWeight r) d = ((m, m), 0)}
      F (diagonalBidegree F r m) := by
  change Module.Basis _ F
    (weightedHomogeneousSubmodule F (variableWeight r) ((m, m), 0))
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact basisRestrictSupport F _

instance finiteDiagonalBidegree (F : Type*) [CommRing F] (r m : ℕ) :
    Module.Finite F (diagonalBidegree F r m) := by
  letI : Finite {d : Exponent // Finsupp.weight (variableWeight r) d = ((m, m), 0)} :=
    (finiteAllowedExponents r m).to_subtype
  exact Module.Finite.of_basis (diagonalBidegreeBasis F r m)

/-- The contraction polynomial `x ⋅ y` in the original variables. -/
def contraction (F : Type*) [CommRing F] : MvPolynomial Variables F :=
  ∑ i : Fin 3, X (.inl i) * X (.inr i)

theorem contraction_weight (F : Type*) [CommRing F] (r : ℕ) :
    (contraction F).IsWeightedHomogeneous (variableWeight r) ((1, 1), 0) := by
  unfold contraction
  apply IsWeightedHomogeneous.sum
  intro i hi
  simpa [variableWeight] using
    (isWeightedHomogeneous_X (R := F) (variableWeight r) (.inl i)).mul
      (isWeightedHomogeneous_X (R := F) (variableWeight r) (.inr i))

private def contractionExponent (i : Fin 3) : Exponent :=
  single (.inl i) 1 + single (.inr i) 1

private theorem contractionExponentInjective : Function.Injective contractionExponent := by
  intro i j h
  by_contra hij
  have he := congrArg (fun d : Exponent => d (.inl i)) h
  simpa [contractionExponent, Finsupp.single_apply, hij, Ne.symm hij] using he

theorem contraction_ne_zero (F : Type*) [CommRing F] [Nontrivial F] :
    contraction F ≠ 0 := by
  have ht (i : Fin 3) :
      (X (.inl i) * X (.inr i) : MvPolynomial Variables F) =
        monomial (contractionExponent i) 1 := by
    simp only [X, monomial_mul, one_mul, contractionExponent]
  have hc : coeff (contractionExponent 0) (contraction F) = 1 := by
    rw [contraction, coeff_sum]
    simp_rw [ht, coeff_monomial, contractionExponentInjective.eq_iff]
    simp
  intro h
  rw [h, coeff_zero] at hc
  exact zero_ne_one hc

/-- Multiplication by the contraction increases both degrees by one. -/
def contractionMap (F : Type*) [CommRing F] (r m : ℕ) :
    diagonalBidegree F r m →ₗ[F] diagonalBidegree F r (m + 1) :=
  ((LinearMap.mulLeft F (contraction F)).comp (diagonalBidegree F r m).subtype).codRestrict
    (diagonalBidegree F r (m + 1)) (fun p => by
      change (contraction F * (p : MvPolynomial Variables F)).IsWeightedHomogeneous
        (variableWeight r) ((m + 1, m + 1), 0)
      simpa [Nat.add_comm] using (contraction_weight F r).mul p.property)

theorem contractionMap_injective (F : Type*) [CommRing F] [IsDomain F] (r m : ℕ) :
    Function.Injective (contractionMap F r m) := by
  intro p q h
  have hp : contraction F * (p : MvPolynomial Variables F) = contraction F * q :=
    congrArg Subtype.val h
  exact Subtype.ext (mul_left_cancel₀ (contraction_ne_zero F) hp)

/-- The actual contraction quotient in bidegree `(m+1,m+1)`. -/
abbrev contractionQuotient (F : Type*) [CommRing F] (r m : ℕ) :=
  diagonalBidegree F r (m + 1) ⧸ LinearMap.range (contractionMap F r m)

#print axioms weightComponents
#print axioms allowedExponent_iff
#print axioms diagonalBidegreeBasis
#print axioms contraction_weight
#print axioms contractionMap_injective

end

end K124.UnitaryPolynomial
