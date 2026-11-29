import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.Newform
import Mathlib.Tactic

namespace K124

open UpperTheory.V.Af UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

/-- The normalized newform has the same parity as its nebentypus.
This direction uses the weight action of the negative identity. -/
theorem oddNewformNebentypus {k : ℕ} (f : Newform k) (hk : Odd k) : f.χ.Odd := by
  let A : SL(2, ℤ) := -1
  have hA : A ∈ Gamma0 f.M := by simp [A]
  have hNonzero : (f.f : ℍ → ℂ) ≠ 0 := by
    intro hZero
    have hOne := f.one
    rw [coef, hZero, qExpansion_zero, map_zero] at hOne
    exact zero_ne_one hOne
  have hExists : ∃ z : ℍ, f.f z ≠ 0 := by
    by_contra! h
    exact hNonzero (funext h)
  obtain ⟨z, hz⟩ := hExists
  have hMove : A • z = z := by simp [A]
  have hDen : denom A z = -1 := by
    rw [ModularGroup.denom_apply]
    simp [A]
  have hPow : (-1 : ℂ) ^ (-(k : ℤ)) = -1 := by
    rw [zpow_neg, zpow_natCast, hk.neg_one_pow, inv_neg, inv_one]
  have hEntry : A 1 1 = (-1 : ℤ) := by simp [A]
  have h := congrFun (f.char A hA) z
  rw [ModularForm.SL_slash_apply, hMove, hDen, hPow, hEntry,
    Int.cast_neg, Int.cast_one] at h
  change f.f z * (-1 : ℂ) = f.χ (-1) * f.f z at h
  rw [mul_comm (f.f z)] at h
  exact (mul_right_cancel₀ hz h).symm

/-- An odd form of level dividing three has level three. -/
theorem oddNewformLevelThree {k : ℕ} (f : Newform k) (hk : Odd k)
    (hLevel : f.M ∣ 3) : f.M = 3 := by
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hLevel with hOne | hThree
  · have h := oddNewformNebentypus f hk
    change f.χ (-1) = -1 at h
    have hEq : (-1 : ZMod f.M) = 1 := by rw [hOne]; decide
    rw [hEq, map_one] at h
    norm_num at h
  · exact hThree

/-- At the two Eisenstein probes every odd level-three character takes
the value used in the concrete Type II Hecke matrix. -/
theorem oddLevelThreeCharacterAtProbes (χ : DirichletCharacter ℂ 3) (hχ : χ.Odd) :
    χ 2 = -1 ∧ χ 5 = -1 := by
  constructor
  · rw [show (2 : ZMod 3) = -1 by decide]
    exact hχ
  · rw [show (5 : ZMod 3) = -1 by decide]
    exact hχ

/-- At the Gaussian probe a character modulo eight has value plus or
minus one. The same involution makes a twist square trivial there. -/
theorem levelEightCharacterAtProbe (χ : DirichletCharacter ℂ 8) :
    (χ 3 = 1 ∨ χ 3 = -1) ∧ χ 3 ^ 2 = 1 := by
  have h : χ 3 ^ 2 = 1 := by
    rw [← map_pow, show (3 : ZMod 8) ^ 2 = 1 by decide, map_one]
  refine ⟨?_, h⟩
  have hzero : (χ 3 - 1) * (χ 3 + 1) = 0 := by
    calc
      _ = χ 3 ^ 2 - 1 := by ring
      _ = 0 := by rw [h, sub_self]
  exact (mul_eq_zero.mp hzero).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

/-- The odd character induced from level four has the value of the
Gaussian adjoint Hecke matrix at three. -/
theorem oddCharacterFromFourAtProbe (χ : DirichletCharacter ℂ 16)
    (hOdd : χ.Odd) (hFactor : χ.FactorsThrough 4) : χ 3 = -1 := by
  obtain ⟨hDiv, ψ, rfl⟩ := hFactor
  change DirichletCharacter.changeLevel hDiv ψ (-1) = -1 at hOdd
  have hNeg := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hDiv
    (⟨-1, 0, by norm_num⟩ : IsCoprime (-1 : ℤ) 16)
  have hThree := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hDiv
    (⟨11, -2, by norm_num⟩ : IsCoprime (3 : ℤ) 16)
  push_cast at hNeg hThree
  rw [hNeg] at hOdd
  rw [hThree, show (3 : ZMod 4) = -1 by decide]
  exact hOdd

#print axioms oddNewformNebentypus
#print axioms oddNewformLevelThree
#print axioms oddLevelThreeCharacterAtProbes
#print axioms levelEightCharacterAtProbe
#print axioms oddCharacterFromFourAtProbe

end K124
