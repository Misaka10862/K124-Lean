import UnitaryNeighborCertificate
import Mathlib.Algebra.BigOperators.Fin

/-! Exact compression of the sum over all representatives to conjugation orbits. -/

namespace K124.UnitaryNeighbors

open scoped BigOperators

namespace ConjugatePair

theorem double_sum_eq_weight_smul {n : ℕ} (p : ConjugatePair n)
    {A : Type*} [AddCommMonoid A] [Star A] (f : Fin n → A)
    (h : f p.partner = star (f p.first)) :
    (2 : ℕ) • (∑ i : Fin p.weight, f (p.index i)) = p.weight • (f p.first + star (f p.first)) := by
  rcases p with ⟨a, b⟩
  cases b with
  | none =>
    have ha : f a = star (f a) := h
    change (2 : ℕ) • (∑ i : Fin 1, f (if i.val = 0 then a else a)) =
      (1 : ℕ) • (f a + star (f a))
    rw [Fin.sum_univ_one]
    simp [← ha, two_nsmul]
  | some b =>
    have hb : f b = star (f a) := h
    change (2 : ℕ) • (∑ i : Fin 2, f (if i.val = 0 then a else b)) =
      (2 : ℕ) • (f a + star (f a))
    rw [Fin.sum_univ_two]
    simp [hb]

end ConjugatePair

namespace NeighborTable

theorem double_sum_eq_weighted_conjugates {b : ℤ} {n m : ℕ} (T : NeighborTable b n m)
    {A : Type*} [AddCommMonoid A] [Star A] (f : Fin n → A)
    (hEnum : T.pairingEnumerates) (hConj : ∀ j, f (T.pairs j).partner = star (f (T.pairs j).first)) :
    (2 : ℕ) • (∑ i, f i) =
      ∑ j, (T.pairs j).weight • (f (T.pairs j).first + star (f (T.pairs j).first)) := by
  have h := Equiv.sum_comp (T.pairIndexEquiv hEnum) f
  change ∑ i : T.Index, f (T.originalIndex i) = _ at h
  rw [← h, Fintype.sum_sigma, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (T.pairs j).double_sum_eq_weight_smul f (hConj j)

end NeighborTable

#print axioms ConjugatePair.double_sum_eq_weight_smul
#print axioms NeighborTable.double_sum_eq_weighted_conjugates

end K124.UnitaryNeighbors
