import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace K124

/-- The local Euler factor at two is a residual unit in weight 62
at each coefficient prime of interest. -/
theorem twoPow62NotOneInResidue {ℓ : ℕ} (hp : ℓ.Prime) (hLarge : 2 ^ 31 < ℓ) :
    (2 : ZMod ℓ) ^ 62 ≠ 1 := by
  intro h
  have hz : (((2 ^ 62 - 1 : ℕ)) : ZMod ℓ) = 0 := by
    rw [Nat.cast_sub (by decide : 1 ≤ (2 : ℕ) ^ 62), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, h, sub_self]
  have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  rw [show (2 ^ 62 - 1 : ℕ) = (2 ^ 31 - 1) * (3 * 715827883) from by decide] at hdvd
  rcases hp.dvd_mul.mp hdvd with h₁ | h₂
  · exact (not_le_of_gt (show (2 ^ 31 - 1 : ℕ) < ℓ by omega))
      (Nat.le_of_dvd (by decide) h₁)
  · rcases hp.dvd_mul.mp h₂ with h₃ | h₄
    · exact (not_le_of_gt (show (3 : ℕ) < ℓ by omega)) (Nat.le_of_dvd (by decide) h₃)
    · exact (not_le_of_gt (show (715827883 : ℕ) < ℓ by omega))
        (Nat.le_of_dvd (by decide) h₄)

#print axioms twoPow62NotOneInResidue

end K124
