import UnitaryBidegreePolynomial
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The coefficient weights for the diagonal subgroup are the weights of
actual substitutions in the six-variable polynomial ring. -/

namespace K124.UnitaryPolynomial

open MvPolynomial
open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F]

/-- The full bidegree space before restrictions on the diagonal weights. -/
abbrev fullBidegree (F : Type*) [CommRing F] (m : ℕ) := diagonalBidegree F 1 m

theorem diagonalBidegree_le_full (r m : ℕ) : diagonalBidegree F r m ≤ fullBidegree F m := by
  intro p hp d hd
  obtain ⟨hl, hr, _⟩ := (allowedExponent_iff r m d).1 (hp hd)
  exact (allowedExponent_iff 1 m d).2 ⟨hl, hr, fun _ => Subsingleton.elim _ _⟩

/-- Replace each variable by its scalar multiple. -/
def scaleVariables (c : Variables → F) : MvPolynomial Variables F →ₐ[F] MvPolynomial Variables F :=
  aeval fun i => C (c i) * X i

/-- Scalar by which scaling the variables multiplies a single monomial. -/
def variableScalingFactor (c : Variables → F) (d : Exponent) : F :=
  ∏ i : Variables, c i ^ d i

theorem scaleVariables_monomial (c : Variables → F) (d : Exponent) (a : F) :
    scaleVariables c (monomial d a) = monomial d (a * variableScalingFactor c d) := by
  rw [scaleVariables, aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, prod_X_pow_eq_monomial]
  have hC : (∏ i ∈ d.support, (C (c i) : MvPolynomial Variables F) ^ d i) =
      C (∏ i ∈ d.support, c i ^ d i) := by
    rw [map_prod]
    simp only [map_pow]
  have hSupport : (∏ i ∈ d.support, c i ^ d i) = variableScalingFactor c d := by
    unfold variableScalingFactor
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hC, hSupport, C_mul_monomial, mul_one, C_mul_monomial]

theorem coeff_scaleVariables (c : Variables → F) (p : MvPolynomial Variables F) (d : Exponent) :
    coeff d (scaleVariables c p) = coeff d p * variableScalingFactor c d := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  simp only [scaleVariables_monomial, coeff_monomial, Finset.sum_ite_eq']
  by_cases hd : d ∈ p.support
  · simp [hd]
  · have hz : coeff d p = 0 := not_not.mp (fun h => hd (MvPolynomial.mem_support_iff.mpr h))
    simp [hd, hz]

/-- Each vector coordinate is multiplied by its unit and the corresponding
covector coordinate by the inverse. -/
def diagonalFactors (u : Fin 3 → Fˣ) : Variables → F
  | .inl i => ↑(u i)
  | .inr i => ↑((u i)⁻¹)

abbrev diagonalScale (u : Fin 3 → Fˣ) := scaleVariables (diagonalFactors u)

def diagonalCharacter (u : Fin 3 → Fˣ) (d : Exponent) : Fˣ :=
  ∏ i : Fin 3, (u i) ^ d (.inl i) * ((u i)⁻¹) ^ d (.inr i)

theorem coeff_diagonalScale (u : Fin 3 → Fˣ) (p : MvPolynomial Variables F) (d : Exponent) :
    coeff d (diagonalScale u p) = coeff d p * (diagonalCharacter u d : F) := by
  rw [coeff_scaleVariables, variableScalingFactor, Fintype.prod_sum_type]
  rw [diagonalCharacter, ← Finset.prod_mul_distrib]
  change _ = coeff d p * (Units.coeHom F (∏ i : Fin 3, (u i) ^ d (.inl i) * ((u i)⁻¹) ^ d (.inr i)))
  simp only [map_prod, map_mul, map_pow, diagonalFactors, Units.coeHom_apply]

private theorem power_mod_root {G : Type*} [Monoid G] {u : G} {r : ℕ}
    (hu : u ^ r = 1) (n : ℕ) : u ^ (n % r) = u ^ n := by
  calc
    _ = u ^ (n % r) * (u ^ r) ^ (n / r) := by rw [hu, one_pow, mul_one]
    _ = u ^ (n % r + r * (n / r)) := by rw [pow_add, pow_mul]
    _ = _ := congrArg (fun k => u ^ k) (Nat.mod_add_div n r)

private theorem rootCoordinateFactor {r : ℕ} (ζ : Fˣ)
    (i : Fin 3) (d : Exponent)
    (u : Fin 3 → rootsOfUnity r F) (hu : ∀ j, (u j : Fˣ) = if j = i then ζ else 1) :
    diagonalCharacter (fun j => (u j : Fˣ)) d = ζ ^ d (.inl i) * ζ⁻¹ ^ d (.inr i) := by
  unfold diagonalCharacter
  rw [Finset.prod_eq_single i]
  · simp [hu]
  · intro j hj hji
    simp [hu, hji]
  · simp

/-- On the full bidegree space, the diagonal fixed vectors are exactly
the polynomials whose supported monomials have the specified zero weight. -/
theorem mem_diagonalBidegree_iff_fixed {r : ℕ} [NeZero r] (m : ℕ) (ζ : Fˣ)
    (hζ : IsPrimitiveRoot ζ r) (p : fullBidegree F m) :
    p.val ∈ diagonalBidegree F r m ↔
    ∀ u : Fin 3 → rootsOfUnity r F, diagonalScale (fun i => (u i : Fˣ)) p.val = p.val := by
  classical
  constructor
  · intro hp u
    apply MvPolynomial.ext
    intro d
    rw [coeff_diagonalScale]
    by_cases hd : coeff d p.val = 0
    · simp [hd]
    have hm := ((allowedExponent_iff r m d).1 (hp hd)).2.2
    have hchar : diagonalCharacter (fun i => (u i : Fˣ)) d = 1 := by
      unfold diagonalCharacter
      apply Finset.prod_eq_one
      intro i _
      have hr := (mem_rootsOfUnity r (u i : Fˣ)).1 (u i).property
      have hmod := (ZMod.natCast_eq_natCast_iff' (d (.inl i)) (d (.inr i)) r).1 (hm i)
      have he : (u i : Fˣ) ^ d (.inl i) = (u i : Fˣ) ^ d (.inr i) := by
        rw [← power_mod_root hr (d (.inl i)), ← power_mod_root hr (d (.inr i)), hmod]
      rw [he, inv_pow, mul_inv_cancel]
    rw [hchar, Units.val_one, mul_one]
  · intro hFixed d hd
    obtain ⟨hl, hr, _⟩ := (allowedExponent_iff 1 m d).1 (p.property hd)
    refine (allowedExponent_iff r m d).2 ⟨hl, hr, fun i => ?_⟩
    let ζu : rootsOfUnity r F := ⟨ζ, (mem_rootsOfUnity r ζ).2 hζ.pow_eq_one⟩
    let u (j : Fin 3) : rootsOfUnity r F := if j = i then ζu else 1
    have hu (j : Fin 3) : (u j : Fˣ) = if j = i then ζ else 1 := by
      by_cases h : j = i <;> simp [u, ζu, h]
    have hc := congrArg (coeff d) (hFixed u)
    rw [coeff_diagonalScale, rootCoordinateFactor ζ i d u hu] at hc
    have hone : (↑(ζ ^ d (.inl i) * ζ⁻¹ ^ d (.inr i)) : F) = 1 := by
      apply mul_left_cancel₀ hd
      simpa only [mul_one] using hc
    have hone' : ζ ^ d (.inl i) * ζ⁻¹ ^ d (.inr i) = 1 := Units.ext hone
    have he : ζ ^ d (.inl i) = ζ ^ d (.inr i) := mul_inv_eq_one.mp (by simpa only [inv_pow] using hone')
    apply (ZMod.natCast_eq_natCast_iff' (d (.inl i)) (d (.inr i)) r).2
    apply hζ.pow_inj (Nat.mod_lt _ (NeZero.pos r)) (Nat.mod_lt _ (NeZero.pos r))
    rw [power_mod_root hζ.pow_eq_one, power_mod_root hζ.pow_eq_one, he]

#print axioms diagonalBidegree_le_full
#print axioms scaleVariables_monomial
#print axioms coeff_diagonalScale
#print axioms mem_diagonalBidegree_iff_fixed

end

end K124.UnitaryPolynomial
