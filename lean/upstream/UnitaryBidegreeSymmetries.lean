import UnitaryBidegreePolynomial
import Mathlib.Algebra.MvPolynomial.Rename

/-! Simultaneous coordinate permutations and exchange of the two polynomial factors. -/

namespace K124.UnitaryPolynomial

open MvPolynomial Finsupp
open scoped BigOperators

noncomputable section

abbrev coordinatePerm (σ : Equiv.Perm (Fin 3)) : Variables ≃ Variables :=
  Equiv.sumCongr σ σ

abbrev variableExchange : Variables ≃ Variables := Equiv.sumComm (Fin 3) (Fin 3)

private def permuteGrade (r : ℕ) (σ : Equiv.Perm (Fin 3)) : Grade r →+ Grade r where
  toFun g := (g.1, fun i => g.2 (σ.symm i))
  map_zero' := rfl
  map_add' _ _ := rfl

private def exchangeGrade (r : ℕ) : Grade r →+ Grade r where
  toFun g := (g.1.swap, -g.2)
  map_zero' := by
    change ((0, 0), -(0 : Fin 3 → ZMod r)) = ((0, 0), 0)
    rw [neg_zero]
  map_add' a b := by
    refine Prod.ext ?_ ?_
    · rfl
    · exact neg_add _ _

private theorem coordinateWeight (r : ℕ) (σ : Equiv.Perm (Fin 3)) (x : Variables) :
    variableWeight r (coordinatePerm σ x) = permuteGrade r σ (variableWeight r x) := by
  cases x with
  | inl x =>
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    change indicator r (σ x) j = indicator r x (σ.symm j)
    simp [indicator, Equiv.symm_apply_eq]
  | inr x =>
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    change -indicator r (σ x) j = -indicator r x (σ.symm j)
    simp [indicator, Equiv.symm_apply_eq]

private theorem exchangeWeight (r : ℕ) (x : Variables) :
    variableWeight r (variableExchange x) = exchangeGrade r (variableWeight r x) := by
  cases x with
  | inl x => rfl
  | inr x =>
    change ((1, 0), indicator r x) = ((1, 0), -(-indicator r x))
    rw [neg_neg]

private theorem weightMapDomain (r : ℕ) (e : Variables → Variables) (D : Grade r →+ Grade r)
    (he : ∀ v, variableWeight r (e v) = D (variableWeight r v)) (d : Exponent) :
    Finsupp.weight (variableWeight r) (d.mapDomain e) =
      D (Finsupp.weight (variableWeight r) d) := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add v n d _ _ ih =>
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
      Finsupp.weight_single, map_nsmul, he, ih]

private def renameBidegree (F : Type*) [CommRing F] (r m : ℕ) (e : Variables ≃ Variables)
    (D : Grade r →+ Grade r)
    (he : ∀ v, variableWeight r (e v) = D (variableWeight r v))
    (hm : D ((m, m), 0) = ((m, m), 0)) :
    diagonalBidegree F r m →ₗ[F] diagonalBidegree F r m :=
  ((rename e).toLinearMap.comp (diagonalBidegree F r m).subtype).codRestrict
    (diagonalBidegree F r m) (fun p => by
      change (rename e (p : MvPolynomial Variables F)).IsWeightedHomogeneous
        (variableWeight r) ((m, m), 0)
      intro d hd
      have hs := MvPolynomial.mem_support_iff.mpr hd
      rw [support_rename_of_injective e.injective] at hs
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hs
      have hp : Finsupp.weight (variableWeight r) d' = ((m, m), 0) :=
        p.property (MvPolynomial.mem_support_iff.mp hd')
      exact (weightMapDomain r e D he d').trans ((congrArg D hp).trans hm))

private def permuteBidegree (F : Type*) [CommRing F] (r m : ℕ) (σ : Equiv.Perm (Fin 3)) :
    diagonalBidegree F r m →ₗ[F] diagonalBidegree F r m :=
  renameBidegree F r m (coordinatePerm σ) (permuteGrade r σ) (coordinateWeight r σ) rfl

/-- The simultaneous permutation representation on the bidegree submodule. -/
def coordinateRepresentation (F : Type*) [CommRing F] (r m : ℕ) :
    Equiv.Perm (Fin 3) →* diagonalBidegree F r m ≃ₗ[F] diagonalBidegree F r m where
  toFun σ := LinearEquiv.ofBijective (permuteBidegree F r m σ) (by
    constructor
    · intro x y h
      exact Subtype.ext (rename_injective (coordinatePerm σ) (coordinatePerm σ).injective
        (congrArg Subtype.val h))
    · intro p
      refine ⟨permuteBidegree F r m σ.symm p, ?_⟩
      apply Subtype.ext
      change rename (coordinatePerm σ) (rename (coordinatePerm σ.symm)
        (p : MvPolynomial Variables F)) = p.val
      rw [rename_rename]
      have h : coordinatePerm σ ∘ coordinatePerm σ.symm = id := by
        funext i
        cases i <;> simp
      rw [h, rename_id_apply])
  map_one' := by
    apply LinearEquiv.ext
    intro p
    apply Subtype.ext
    change rename (coordinatePerm 1) (p : MvPolynomial Variables F) = p.val
    have h : (coordinatePerm 1 : Variables → Variables) = id := by
      funext i
      cases i <;> rfl
    rw [h, rename_id_apply]
  map_mul' σ τ := by
    apply LinearEquiv.ext
    intro p
    apply Subtype.ext
    change rename (coordinatePerm (σ * τ)) (p : MvPolynomial Variables F) =
      rename (coordinatePerm σ) (rename (coordinatePerm τ) p.val)
    rw [rename_rename]
    have h : (coordinatePerm (σ * τ) : Variables → Variables) =
        coordinatePerm σ ∘ coordinatePerm τ := by
      funext i
      cases i <;> rfl
    rw [h]

/-- The linear involution swapping vector and covector variables. -/
def exchangeBidegree (F : Type*) [CommRing F] (r m : ℕ) :
    diagonalBidegree F r m →ₗ[F] diagonalBidegree F r m :=
  renameBidegree F r m variableExchange (exchangeGrade r) (exchangeWeight r) (by
    change ((m, m), -(0 : Fin 3 → ZMod r)) = ((m, m), 0)
    rw [neg_zero])

theorem exchangeBidegree_involutive (F : Type*) [CommRing F] (r m : ℕ)
    (p : diagonalBidegree F r m) :
    exchangeBidegree F r m (exchangeBidegree F r m p) = p := by
  apply Subtype.ext
  change rename variableExchange (rename variableExchange (p : MvPolynomial Variables F)) = p.val
  rw [rename_rename]
  have h : variableExchange ∘ variableExchange = id := by funext i; cases i <;> rfl
  rw [h, rename_id_apply]

theorem exchange_commutes_with_coordinates (F : Type*) [CommRing F] (r m : ℕ)
    (σ : Equiv.Perm (Fin 3)) (p : diagonalBidegree F r m) :
    exchangeBidegree F r m (coordinateRepresentation F r m σ p) =
      coordinateRepresentation F r m σ (exchangeBidegree F r m p) := by
  apply Subtype.ext
  change rename variableExchange (rename (coordinatePerm σ) (p : MvPolynomial Variables F)) =
    rename (coordinatePerm σ) (rename variableExchange p.val)
  rw [rename_rename, rename_rename]
  have h : variableExchange ∘ coordinatePerm σ = coordinatePerm σ ∘ variableExchange := by
    funext i
    cases i <;> rfl
  rw [h]

/-- A coordinate permutation transports the coefficient at each monomial exponent. -/
theorem coeff_coordinateRepresentation (F : Type*) [CommRing F] (r m : ℕ)
    (σ : Equiv.Perm (Fin 3)) (p : diagonalBidegree F r m) (d : Exponent) :
    coeff (d.mapDomain (coordinatePerm σ)) (coordinateRepresentation F r m σ p).val =
      coeff d p.val :=
  coeff_rename_mapDomain (coordinatePerm σ) (coordinatePerm σ).injective p.val d

/-- Exchange transports the coefficient to the exponent with both blocks interchanged. -/
theorem coeff_exchangeBidegree (F : Type*) [CommRing F] (r m : ℕ)
    (p : diagonalBidegree F r m) (d : Exponent) :
    coeff (d.mapDomain variableExchange) (exchangeBidegree F r m p).val = coeff d p.val :=
  coeff_rename_mapDomain variableExchange variableExchange.injective p.val d

private theorem contraction_rename_coordinates (F : Type*) [CommRing F]
    (σ : Equiv.Perm (Fin 3)) : rename (coordinatePerm σ) (contraction F) = contraction F := by
  let term (i : Fin 3) : MvPolynomial Variables F := X (.inl i) * X (.inr i)
  unfold contraction
  simp_rw [map_sum, map_mul, rename_X]
  change (∑ i, term (σ i)) = ∑ i, term i
  exact Equiv.sum_comp σ term

private theorem contraction_rename_exchange (F : Type*) [CommRing F] :
    rename variableExchange (contraction F) = contraction F := by
  unfold contraction
  simp_rw [map_sum, map_mul, rename_X]
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

/-- The contraction is equivariant for the actual permutation representation. -/
theorem contraction_equivariant (F : Type*) [CommRing F] (r m : ℕ)
    (σ : Equiv.Perm (Fin 3)) (p : diagonalBidegree F r m) :
    contractionMap F r m (coordinateRepresentation F r m σ p) =
      coordinateRepresentation F r (m + 1) σ (contractionMap F r m p) := by
  apply Subtype.ext
  change contraction F * rename (coordinatePerm σ) (p : MvPolynomial Variables F) =
    rename (coordinatePerm σ) (contraction F * p.val)
  rw [map_mul, contraction_rename_coordinates]

/-- Exchange commutes with multiplication by the contraction. -/
theorem contraction_commutes_exchange (F : Type*) [CommRing F] (r m : ℕ)
    (p : diagonalBidegree F r m) :
    contractionMap F r m (exchangeBidegree F r m p) =
      exchangeBidegree F r (m + 1) (contractionMap F r m p) := by
  apply Subtype.ext
  change contraction F * rename variableExchange (p : MvPolynomial Variables F) =
    rename variableExchange (contraction F * p.val)
  rw [map_mul, contraction_rename_exchange]

#print axioms coordinateRepresentation
#print axioms exchangeBidegree_involutive
#print axioms exchange_commutes_with_coordinates
#print axioms coeff_coordinateRepresentation
#print axioms coeff_exchangeBidegree
#print axioms contraction_equivariant
#print axioms contraction_commutes_exchange

end

end K124.UnitaryPolynomial
