import FiniteCertificate
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace K124

open private coprimeOfBoundedPowers from FiniteCertificate

private theorem boundedSmallBases :
    ((smallPrimePowers.take 10).all fun f => decide (0 < f.1 ∧ f.1 ≤ 83)) = true := by
  decide +kernel

private theorem splitSmallPart :
    smallPart = ((smallPrimePowers.take 10).map fun f => f.1 ^ f.2).prod *
      (643 ^ 2 * 277036009 ^ 3) := by
  decide +kernel

/-- The remaining candidates above 83 consist of the primes captured by
the original Gaussian modulus and two additional explicit primes. -/
theorem gaussianCandidateCoverAbove83 {p : ℕ} (hp : p.Prime) (h83 : 83 < p)
    (h2 : p ∣ obstruction2) (h5 : p ∣ obstruction5) :
    p ∣ candidate ∨ p = 643 ∨ p = 277036009 := by
  have hGcd := Nat.dvd_gcd h2 h5
  rw [obstructionGcd, gcdSmallPartFactorization] at hGcd
  rcases hp.dvd_mul.mp hGcd with hSmall | hRemaining
  · rw [splitSmallPart] at hSmall
    have hCoprime : Nat.Coprime p ((smallPrimePowers.take 10).map fun f => f.1 ^ f.2).prod := by
      apply coprimeOfBoundedPowers ⟨hp.two_le, fun _ h => (Nat.dvd_prime hp).mp h⟩
      intro f hf
      obtain ⟨hpos, hle⟩ := of_decide_eq_true (List.all_eq_true.mp boundedSmallBases f hf)
      exact ⟨hpos, hle.trans_lt h83⟩
    rcases hp.dvd_mul.mp (hCoprime.dvd_of_dvd_mul_left hSmall) with ha | hb
    · have hPrime : (643 : ℕ).Prime := by native_decide
      exact Or.inr (Or.inl ((Nat.dvd_prime hPrime).mp (hp.dvd_of_dvd_pow ha) |>.resolve_left hp.ne_one))
    · have hPrime : (277036009 : ℕ).Prime := by native_decide
      exact Or.inr (Or.inr ((Nat.dvd_prime hPrime).mp (hp.dvd_of_dvd_pow hb) |>.resolve_left hp.ne_one))
  · have hPow : p ∣ candidate ^ 3 := by
      rw [radicalCover]
      exact hRemaining.trans (Nat.dvd_mul_right remainingPart coverQuotient)
    exact Or.inl (hp.dvd_of_dvd_pow hPow)

/-- A prime above 83 satisfies the weight restriction for the pointwise theorem. -/
theorem weightCondition62 {p : ℕ} (hp : p.Prime) (h83 : 83 < p) : ¬ p - 1 ∣ 2 * 62 := by
  rintro ⟨m, hm⟩
  have hmPos : 0 < m := by
    by_contra hn
    have hz : m = 0 := by omega
    simp [hz] at hm
  by_cases hOne : m = 1
  · have h125 : p = 125 := by simp only [hOne, mul_one] at hm; omega
    exact (by decide : ¬ (125 : ℕ).Prime) (h125 ▸ hp)
  · have hmul : (p - 1) * 2 ≤ (p - 1) * m := Nat.mul_le_mul_left _ (by omega)
    omega

#print axioms gaussianCandidateCoverAbove83
#print axioms weightCondition62

end K124
