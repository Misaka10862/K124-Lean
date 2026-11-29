import UnitaryBidegreeSymmetries
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold
import Mathlib.Logic.Equiv.Set

/-! A multiset of paired exponents classifies the coordinate permutation orbit. -/

namespace K124.UnitaryPolynomial

open scoped BigOperators

noncomputable section

private def finiteKey {ι α : Type*} [Fintype ι] (f : ι → α) : Multiset α :=
  (Finset.univ : Finset ι).val.map f

private theorem finiteKey_comp {ι α : Type*} [Fintype ι]
    (f : ι → α) (σ : Equiv.Perm ι) :
    finiteKey (f ∘ σ) = finiteKey f := by
  have h : (Finset.univ : Finset ι).map σ.toEmbedding = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_map.2 ⟨σ.symm i, Finset.mem_univ _, σ.apply_symm_apply i⟩
  have hv := congrArg Finset.val h
  change ((Finset.univ : Finset ι).val.map σ) = (Finset.univ : Finset ι).val at hv
  unfold finiteKey
  rw [← Multiset.map_map, hv]

private theorem countMapEqCardFilter {ι α : Type*} [DecidableEq α]
    (s : Multiset ι) (f : ι → α) (a : α) :
    (s.map f).count a = (s.filter (fun i => f i = a)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    by_cases hi : f i = a
    · simp [Multiset.count_cons, hi, ih]
    · simp [Multiset.count_cons, hi, Ne.symm hi, ih]

private theorem cardFiberEqCount {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) (a : α) :
    Fintype.card {i : ι // f i = a} = (finiteKey f).count a := by
  rw [Fintype.card_subtype (fun i => f i = a)]
  exact (countMapEqCardFilter (Finset.univ : Finset ι).val f a).symm

private theorem permOfFiniteKeyEq {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f g : ι → α) (h : finiteKey f = finiteKey g) :
    ∃ σ : Equiv.Perm ι, ∀ i, g (σ i) = f i := by
  let e (a : α) : {i : ι // f i = a} ≃ {i : ι // g i = a} :=
    Fintype.equivOfCardEq (by rw [cardFiberEqCount, cardFiberEqCount, h])
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  intro i
  exact (e (f i) ⟨i, rfl⟩).property

/-- Exponents of the vector and covector variables at one coordinate. -/
def exponentPairs (d : Exponent) (i : Fin 3) : ℕ × ℕ :=
  (d (.inl i), d (.inr i))

/-- The three paired exponents with their multiplicities. -/
def exponentKey (d : Exponent) : Multiset (ℕ × ℕ) :=
  finiteKey (exponentPairs d)

private theorem exponentPairsPermute (d : Exponent) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    exponentPairs (d.mapDomain (coordinatePerm σ)) (σ i) = exponentPairs d i := by
  exact Prod.ext (Finsupp.mapDomain_apply (coordinatePerm σ).injective d (.inl i))
    (Finsupp.mapDomain_apply (coordinatePerm σ).injective d (.inr i))

/-- The exponent multiset is unchanged by coordinate permutations. -/
theorem exponentKey_permute (d : Exponent) (σ : Equiv.Perm (Fin 3)) :
    exponentKey (d.mapDomain (coordinatePerm σ)) = exponentKey d := by
  unfold exponentKey
  rw [← finiteKey_comp (exponentPairs (d.mapDomain (coordinatePerm σ))) σ]
  congr 1
  exact funext (exponentPairsPermute d σ)

/-- Equality of exponent multisets gives a simultaneous permutation of the
vector and covector indices. -/
theorem exponentKey_eq_iff (d e : Exponent) :
    exponentKey d = exponentKey e ↔
      ∃ σ : Equiv.Perm (Fin 3), e = d.mapDomain (coordinatePerm σ) := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := permOfFiniteKeyEq (exponentPairs d) (exponentPairs e) h
    refine ⟨σ, ?_⟩
    apply Finsupp.ext
    intro j
    obtain ⟨i, rfl⟩ := (coordinatePerm σ).surjective j
    rw [Finsupp.mapDomain_apply (coordinatePerm σ).injective]
    cases i with
    | inl i => exact congrArg Prod.fst (hσ i)
    | inr i => exact congrArg Prod.snd (hσ i)
  · rintro ⟨σ, rfl⟩
    exact (exponentKey_permute d σ).symm

/-- Exchange swaps the entries in each pair of the exponent multiset. -/
theorem exponentKey_exchange (d : Exponent) :
    exponentKey (d.mapDomain variableExchange) = (exponentKey d).map Prod.swap := by
  unfold exponentKey finiteKey
  rw [Multiset.map_map]
  congr 1
  funext i
  exact Prod.ext (Finsupp.mapDomain_apply variableExchange.injective d (.inr i))
    (Finsupp.mapDomain_apply variableExchange.injective d (.inl i))

#print axioms exponentKey_eq_iff
#print axioms exponentKey_exchange

end

end K124.UnitaryPolynomial
