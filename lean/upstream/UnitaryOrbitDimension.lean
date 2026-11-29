import FiniteNegativeFunctions
import UnitaryExponentOrbits
import UnitaryPolynomialQuotient

/-! Monomial coefficients identify the negative invariant space with
negative functions on admissible exponent orbits. -/

namespace K124.UnitaryPolynomial

open MvPolynomial
open scoped BigOperators

noncomputable section

private abbrev Allowed (r m : ℕ) :=
  {d : Exponent // Finsupp.weight (variableWeight r) d = ((m, m), 0)}

private instance allowedFintype (r m : ℕ) : Fintype (Allowed r m) :=
  (finiteAllowedExponents r m).fintype

/-- A simultaneous coordinate-permutation orbit of admissible exponents. -/
def ExponentOrbit (r m : ℕ) := Set.range (fun d : Allowed r m => exponentKey d.val)

private def orbitOf (r m : ℕ) (d : Allowed r m) : ExponentOrbit r m :=
  ⟨exponentKey d.val, ⟨d, rfl⟩⟩

private def representative {r m : ℕ} (o : ExponentOrbit r m) : Allowed r m :=
  o.property.choose

@[simp] private theorem orbitOfRepresentative {r m : ℕ} (o : ExponentOrbit r m) :
    orbitOf r m (representative o) = o := Subtype.ext o.property.choose_spec

instance (r m : ℕ) : Fintype (ExponentOrbit r m) :=
  Fintype.ofSurjective (orbitOf r m) (fun o => ⟨representative o, orbitOfRepresentative o⟩)

instance (r m : ℕ) : DecidableEq (ExponentOrbit r m) := Classical.decEq _

private theorem allowedRename (r m : ℕ) (e : Variables ≃ Variables)
    (T : diagonalBidegree ℤ r m → diagonalBidegree ℤ r m)
    (hT : ∀ p d, coeff (d.mapDomain e) (T p).val = coeff d p.val)
    (d : Allowed r m) : Finsupp.weight (variableWeight r) (d.val.mapDomain e) = ((m, m), 0) := by
  let p : diagonalBidegree ℤ r m := ⟨monomial d.val 1,
    isWeightedHomogeneous_monomial _ _ _ d.property⟩
  have h : coeff (d.val.mapDomain e) (T p).val ≠ 0 := by
    rw [hT p d.val]
    change coeff d.val (monomial d.val (1 : ℤ)) ≠ 0
    simp [coeff_monomial]
  exact (T p).property h

private def permuteAllowed (r m : ℕ) (σ : Equiv.Perm (Fin 3)) (d : Allowed r m) : Allowed r m :=
  ⟨d.val.mapDomain (coordinatePerm σ), allowedRename r m (coordinatePerm σ)
    (coordinateRepresentation ℤ r m σ) (coeff_coordinateRepresentation ℤ r m σ) d⟩

private def exchangeAllowed (r m : ℕ) (d : Allowed r m) : Allowed r m :=
  ⟨d.val.mapDomain variableExchange, allowedRename r m variableExchange
    (exchangeBidegree ℤ r m) (coeff_exchangeBidegree ℤ r m) d⟩

private theorem orbitOfPermute {r m : ℕ} (d : Allowed r m) (σ : Equiv.Perm (Fin 3)) :
    orbitOf r m (permuteAllowed r m σ d) = orbitOf r m d :=
  Subtype.ext (exponentKey_permute d.val σ)

/-- Exchanging left and right exponents permutes the admissible orbits. -/
def orbitExchange (r m : ℕ) (o : ExponentOrbit r m) : ExponentOrbit r m :=
  ⟨o.val.map Prod.swap, exchangeAllowed r m (representative o), by
    change exponentKey ((representative o).val.mapDomain variableExchange) = o.val.map Prod.swap
    exact (exponentKey_exchange (representative o).val).trans
      (congrArg (fun s : Multiset (ℕ × ℕ) => s.map Prod.swap)
        (congrArg Subtype.val (orbitOfRepresentative o)))⟩

@[simp] private theorem orbitOfExchange {r m : ℕ} (d : Allowed r m) :
    orbitOf r m (exchangeAllowed r m d) = orbitExchange r m (orbitOf r m d) :=
  Subtype.ext (exponentKey_exchange d.val)

theorem orbitExchange_involutive (r m : ℕ) : Function.Involutive (orbitExchange r m) := by
  intro o
  apply Subtype.ext
  change (o.val.map Prod.swap).map Prod.swap = o.val
  rw [Multiset.map_map]
  have h : (Prod.swap : ℕ × ℕ → ℕ × ℕ) ∘ Prod.swap = id := by
    funext x
    exact Prod.swap_swap x
  rw [h, Multiset.map_id]

variable (F : Type*) [Field F] (r m : ℕ)

private abbrev NegativeBidegree :=
  fixedNegative (coordinateRepresentation F r m) (exchangeBidegree F r m)

private theorem coefficientOnOrbit (p : NegativeBidegree F r m) (d e : Allowed r m)
    (h : orbitOf r m d = orbitOf r m e) : coeff d.val p.val.val = coeff e.val p.val.val := by
  have hk := congrArg Subtype.val h
  obtain ⟨σ, hσ⟩ := (exponentKey_eq_iff d.val e.val).1 hk
  rw [hσ]
  exact ((mem_fixedNegative_iff_coeff F r m p.val).mp p.property).1 σ d.val |>.symm

private def toOrbitFunctions : NegativeBidegree F r m →ₗ[F] negativeFunctions F (orbitExchange r m) where
  toFun p := ⟨fun o => coeff (representative o).val p.val.val, fun o => by
    have h : orbitOf r m (exchangeAllowed r m (representative o)) =
        orbitOf r m (representative (orbitExchange r m o)) := by simp
    have hcoeff := (coefficientOnOrbit F r m p _ _ h).symm
    exact hcoeff.trans (((mem_fixedNegative_iff_coeff F r m p.val).mp p.property).2
      (representative o).val)⟩
  map_add' p q := by
    apply Subtype.ext
    funext o
    exact coeff_add _ _ _
  map_smul' c p := by
    apply Subtype.ext
    funext o
    exact coeff_smul _ _ _

private theorem coeff_of_disallowed (p : diagonalBidegree F r m) (d : Exponent)
    (hd : ¬ Finsupp.weight (variableWeight r) d = ((m, m), 0)) : coeff d p.val = 0 :=
  not_not.mp (mt (fun hc => p.property hc) hd)

private theorem transportedCoeffZero (p : diagonalBidegree F r m) (d : Exponent)
    (hd : ¬ Finsupp.weight (variableWeight r) d = ((m, m), 0)) :
    (∀ σ : Equiv.Perm (Fin 3), coeff (d.mapDomain (coordinatePerm σ)) p.val = 0) ∧
    coeff (d.mapDomain variableExchange) p.val = 0 := by
  constructor
  · intro σ
    have hinv : (d.mapDomain (coordinatePerm σ)).mapDomain (coordinatePerm σ.symm) = d := by
      rw [← Finsupp.mapDomain_comp]
      have h : coordinatePerm σ.symm ∘ coordinatePerm σ = id := by
        funext i
        cases i <;> simp
      rw [h, Finsupp.mapDomain_id]
    have h := coeff_coordinateRepresentation F r m σ.symm p (d.mapDomain (coordinatePerm σ))
    rw [hinv, coeff_of_disallowed F r m (coordinateRepresentation F r m σ.symm p) d hd] at h
    exact h.symm
  · have hinv : (d.mapDomain variableExchange).mapDomain variableExchange = d := by
      rw [← Finsupp.mapDomain_comp]
      have h : variableExchange ∘ variableExchange = id := by
        funext i
        cases i <;> rfl
      rw [h, Finsupp.mapDomain_id]
    have h := coeff_exchangeBidegree F r m p (d.mapDomain variableExchange)
    rw [hinv, coeff_of_disallowed F r m (exchangeBidegree F r m p) d hd] at h
    exact h.symm

private def fromOrbitFunctions (f : ExponentOrbit r m → F) : diagonalBidegree F r m :=
  ⟨∑ d : Allowed r m, monomial d.val (f (orbitOf r m d)), by
    apply IsWeightedHomogeneous.sum
    intro d hd
    exact isWeightedHomogeneous_monomial _ _ _ d.property⟩

private theorem coeffFromOrbitFunctions (f : ExponentOrbit r m → F) (d : Allowed r m) :
    coeff d.val (fromOrbitFunctions F r m f).val = f (orbitOf r m d) := by
  classical
  change coeff d.val (∑ e : Allowed r m, monomial e.val (f (orbitOf r m e))) = _
  rw [coeff_sum, Finset.sum_eq_single d]
  · simp [coeff_monomial]
  · intro e he h
    have hne : e.val ≠ d.val := fun hh => h (Subtype.ext hh)
    simp [coeff_monomial, hne, Ne.symm hne]
  · simp

private theorem toOrbitFunctions_bijective : Function.Bijective (toOrbitFunctions F r m) := by
  classical
  constructor
  · intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    apply MvPolynomial.ext
    intro d
    by_cases hd : Finsupp.weight (variableWeight r) d = ((m, m), 0)
    · let a : Allowed r m := ⟨d, hd⟩
      let o := orbitOf r m a
      have hc := congrFun (congrArg Subtype.val hpq) o
      have horbit : orbitOf r m a = orbitOf r m (representative o) := (orbitOfRepresentative o).symm
      exact (coefficientOnOrbit F r m p a _ horbit).trans
        (hc.trans (coefficientOnOrbit F r m q a _ horbit).symm)
    · rw [coeff_of_disallowed F r m p.val d hd, coeff_of_disallowed F r m q.val d hd]
  · intro f
    let p := fromOrbitFunctions F r m f.val
    have hp : p ∈ NegativeBidegree F r m := by
      apply (mem_fixedNegative_iff_coeff F r m p).2
      refine ⟨fun σ d => ?_, fun d => ?_⟩
      · by_cases hd : Finsupp.weight (variableWeight r) d = ((m, m), 0)
        · let a : Allowed r m := ⟨d, hd⟩
          exact (coeffFromOrbitFunctions F r m f.val (permuteAllowed r m σ a)).trans
            ((congrArg f.val (orbitOfPermute a σ)).trans (coeffFromOrbitFunctions F r m f.val a).symm)
        · rw [(transportedCoeffZero F r m p d hd).1 σ, coeff_of_disallowed F r m p d hd]
      · by_cases hd : Finsupp.weight (variableWeight r) d = ((m, m), 0)
        · let a : Allowed r m := ⟨d, hd⟩
          calc
            coeff (d.mapDomain variableExchange) p.val = f.val (orbitExchange r m (orbitOf r m a)) := by
              rw [← orbitOfExchange a]
              exact coeffFromOrbitFunctions F r m f.val (exchangeAllowed r m a)
            _ = -coeff d p.val := by rw [f.property, ← coeffFromOrbitFunctions F r m f.val a]
        · rw [(transportedCoeffZero F r m p d hd).2, coeff_of_disallowed F r m p d hd, neg_zero]
    refine ⟨⟨p, hp⟩, Subtype.ext (funext fun o => ?_)⟩
    change coeff (representative o).val p.val = f.val o
    rw [coeffFromOrbitFunctions, orbitOfRepresentative]

/-- Pairs of admissible exponent multisets interchanged by exchange. -/
def negativeExponentOrbitCount (r m : ℕ) : ℕ :=
  (Fintype.card (ExponentOrbit r m) - Fintype.card {o : ExponentOrbit r m // orbitExchange r m o = o}) / 2

/-- The negative dimension in degree `(m,m)` comes from the two-element
exchange orbits of the admissible exponent multisets. -/
theorem finrankNegativeBidegree [CharZero F] :
    Module.finrank F (NegativeBidegree F r m) = negativeExponentOrbitCount r m := by
  rw [(LinearEquiv.ofBijective _ (toOrbitFunctions_bijective F r m)).finrank_eq]
  exact finrankNegativeFunctions F (orbitExchange_involutive r m)

/-- The negative dimension of the contraction quotient is the difference of
the two counts of exchanged pairs of admissible exponent multisets. -/
theorem finrankNegativeContractionQuotientByOrbits [CharZero F] :
    Module.finrank F (fixedNegative (coordinateQuotientRepresentation F r m)
      (exchangeQuotient F r m)) = negativeExponentOrbitCount r (m + 1) - negativeExponentOrbitCount r m := by
  rw [finrankNegativePolynomialQuotient, finrankNegativeBidegree, finrankNegativeBidegree]

#print axioms orbitExchange_involutive
#print axioms finrankNegativeBidegree
#print axioms finrankNegativeContractionQuotientByOrbits

end

end K124.UnitaryPolynomial
