import UnitaryDiagonalPolynomials
import UnitaryPolynomialQuotient

/-! The signed orbit columns used in the matrix computations are actual
fixed negative polynomial classes. -/

namespace K124.UnitaryPolynomial

open MvPolynomial
open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F]

private def orbitSum (r m : ℕ) (p : diagonalBidegree F r m) : diagonalBidegree F r m :=
  ∑ σ : Equiv.Perm (Fin 3), coordinateRepresentation F r m σ p

private theorem orbitSum_fixed (r m : ℕ) (p : diagonalBidegree F r m) (σ : Equiv.Perm (Fin 3)) :
    coordinateRepresentation F r m σ (orbitSum r m p) = orbitSum r m p := by
  unfold orbitSum
  rw [map_sum]
  simp_rw [← LinearEquiv.mul_apply, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => coordinateRepresentation F r m τ p)

/-- Sum all coordinate permutations of the seed and subtract the swapped sum. -/
def signedOrbitBidegree (r m : ℕ) (p : diagonalBidegree F r m) :
    fixedNegative (coordinateRepresentation F r m) (exchangeBidegree F r m) :=
  ⟨orbitSum r m p - exchangeBidegree F r m (orbitSum r m p), by
    refine ⟨fun σ => ?_, ?_⟩
    · rw [map_sub, ← exchange_commutes_with_coordinates F r m, orbitSum_fixed]
    · rw [map_sub, exchangeBidegree_involutive, neg_sub]⟩

/-- The corresponding column vector in the negative contraction quotient. -/
def signedOrbitClass (r m : ℕ) (p : diagonalBidegree F r (m + 1)) :
    fixedNegative (coordinateQuotientRepresentation F r m) (exchangeQuotient F r m) :=
  mapFixedNegative (coordinateRepresentation F r (m + 1)) (coordinateQuotientRepresentation F r m)
    (exchangeBidegree F r (m + 1)) (exchangeQuotient F r m) (contractionProjection F r m)
    (fun _ _ => rfl) (fun _ => rfl) (signedOrbitBidegree r (m + 1) p)

private theorem eval_orbitSum (r m : ℕ) (p : diagonalBidegree F r m) (a : Variables → F) :
    MvPolynomial.eval a (orbitSum r m p).val =
      ∑ σ : Equiv.Perm (Fin 3), MvPolynomial.eval (a ∘ coordinatePerm σ) p.val := by
  change MvPolynomial.eval a ((diagonalBidegree F r m).subtype
    (∑ σ : Equiv.Perm (Fin 3), coordinateRepresentation F r m σ p)) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact MvPolynomial.eval_rename (coordinatePerm σ) a p.val

theorem eval_signedOrbitBidegree (r m : ℕ) (p : diagonalBidegree F r m) (a : Variables → F) :
    MvPolynomial.eval a (signedOrbitBidegree r m p).val.val =
      ∑ σ : Equiv.Perm (Fin 3), (MvPolynomial.eval (a ∘ coordinatePerm σ) p.val -
        MvPolynomial.eval ((a ∘ variableExchange) ∘ coordinatePerm σ) p.val) := by
  change MvPolynomial.eval a ((orbitSum r m p).val -
    rename variableExchange (orbitSum r m p).val) = _
  rw [map_sub, MvPolynomial.eval_rename, eval_orbitSum, eval_orbitSum, Finset.sum_sub_distrib]

/-- A single allowed exponent produces the seed monomial of a signed orbit. -/
def orbitSeed (r m : ℕ) (d : Exponent)
    (hd : Finsupp.weight (variableWeight r) d = ((m, m), 0)) : diagonalBidegree F r m :=
  ⟨monomial d 1, isWeightedHomogeneous_monomial _ _ _ hd⟩

private theorem eval_seed (r m : ℕ) (d : Exponent)
    (hd : Finsupp.weight (variableWeight r) d = ((m, m), 0)) (a : Variables → F) :
    MvPolynomial.eval a (orbitSeed r m d hd).val = variableScalingFactor a d := by
  change MvPolynomial.eval a (monomial d (1 : F)) = _
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod, variableScalingFactor]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

/-- An entry obtained from a monomial seed is the sum of the six products
with the six swapped products subtracted. -/
theorem eval_signedOrbitSeed (r m : ℕ) (d : Exponent)
    (hd : Finsupp.weight (variableWeight r) d = ((m, m), 0)) (x y : Fin 3 → F) :
    MvPolynomial.eval (Sum.elim x y) (signedOrbitBidegree r m (orbitSeed r m d hd)).val.val =
      ∑ σ : Equiv.Perm (Fin 3),
        ((∏ i : Fin 3, x (σ i) ^ d (.inl i)) * (∏ i : Fin 3, y (σ i) ^ d (.inr i)) -
          (∏ i : Fin 3, x (σ i) ^ d (.inr i)) * (∏ i : Fin 3, y (σ i) ^ d (.inl i))) := by
  rw [eval_signedOrbitBidegree]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [eval_seed, variableScalingFactor, Fintype.prod_sum_type]
  change (∏ i : Fin 3, x (σ i) ^ d (.inl i)) * (∏ i : Fin 3, y (σ i) ^ d (.inr i)) -
    (∏ i : Fin 3, y (σ i) ^ d (.inl i)) * (∏ i : Fin 3, x (σ i) ^ d (.inr i)) = _
  rw [mul_comm (∏ i : Fin 3, y (σ i) ^ d (.inl i))]

#print axioms signedOrbitClass
#print axioms eval_signedOrbitBidegree
#print axioms eval_signedOrbitSeed

end

end K124.UnitaryPolynomial
