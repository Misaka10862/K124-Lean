import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Common denominators in finite free modules over a localization away from one element. -/

namespace K124

open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable (t : R) [IsLocalization.Away t S]

/-- One power of the inverted element clears all coordinates in a finite family. -/
theorem awayCommonDenominator {ι : Type*} [Fintype ι] (x : ι → S) :
    ∃ (k : ℕ) (a : ι → R), ∀ i, (algebraMap R S t)^k * x i = algebraMap R S (a i) := by
  classical
  choose n a h using fun i => IsLocalization.Away.surj t (x i)
  let k := ∑ i, n i
  refine ⟨k, fun i => t^(k - n i) * a i, fun i => ?_⟩
  have hi : n i ≤ k := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  calc
    (algebraMap R S t)^k * x i =
        (algebraMap R S t)^(k - n i) * (x i * (algebraMap R S t)^(n i)) := by
      conv_lhs => rw [show k = k - n i + n i from (Nat.sub_add_cancel hi).symm]
      rw [pow_add, mul_assoc, mul_comm ((algebraMap R S t)^(n i))]
    _ = algebraMap R S (t^(k - n i) * a i) := by
      rw [h i, map_mul, map_pow]

/-- Two coordinate vectors can be cleared by the same power. -/
theorem awayCommonDenominatorPair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → S) (y : κ → S) :
    ∃ (k : ℕ) (a : ι → R) (b : κ → R),
      (∀ i, (algebraMap R S t)^k * x i = algebraMap R S (a i)) ∧
      (∀ j, (algebraMap R S t)^k * y j = algebraMap R S (b j)) := by
  obtain ⟨k, z, hz⟩ := awayCommonDenominator t (Sum.elim x y)
  exact ⟨k, z ∘ Sum.inl, z ∘ Sum.inr, fun i => hz (.inl i), fun j => hz (.inr j)⟩

#print axioms awayCommonDenominator
#print axioms awayCommonDenominatorPair

end K124
