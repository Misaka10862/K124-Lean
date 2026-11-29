import FiniteCertificate
import Mathlib.Tactic

namespace K124

/-- These are the small odd primes for which the class number input is
still needed after using the two Eisenstein obstructions. -/
def smallOddPrimesForClassNumbers62 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 41, 83]

private theorem smallPrimeGcdCheck :
    ∀ p : Fin 84, p.val.Prime → 2 < p.val →
      p.val ∈ smallOddPrimesForClassNumbers62 ∨ (5 < p.val ∧ ¬ p.val ∣ recordedGcd) := by
  decide +kernel

/-- Except for the listed regular primes, an odd prime at most 83 is
strictly greater than both probe primes and misses a tested obstruction. -/
theorem smallOddPrimeClassNumberOrUnobstructed62 {ℓ : ℕ} (hp : ℓ.Prime)
    (hOdd : 2 < ℓ) (hBound : ℓ ≤ 83) :
    ℓ ∈ smallOddPrimesForClassNumbers62 ∨ (5 < ℓ ∧ (¬ ℓ ∣ obstruction2 ∨ ¬ ℓ ∣ obstruction5)) := by
  rcases smallPrimeGcdCheck ⟨ℓ, by omega⟩ hp hOdd with hl | ⟨hFive, hGcd⟩
  · exact Or.inl hl
  · refine Or.inr ⟨hFive, ?_⟩
    by_cases hTwo : ℓ ∣ obstruction2
    · refine Or.inr fun hProbe5 => hGcd ?_
      rw [← obstructionGcd]
      exact Nat.dvd_gcd hTwo hProbe5
    · exact Or.inl hTwo

#print axioms smallOddPrimeClassNumberOrUnobstructed62

end K124
