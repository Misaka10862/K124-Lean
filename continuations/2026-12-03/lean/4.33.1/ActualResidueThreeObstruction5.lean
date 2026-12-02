import Mathlib

/-! A finite-field calculation used by the actual Eisenstein frame audit. -/

namespace K124.UnitaryNeighbors

/-- Every endomorphism of a field of cardinality three is the identity.
This form avoids any chosen identification with `ZMod 3`. -/
theorem fieldCardThree_ringHom_apply
    {k : Type} [Field k] [Fintype k]
    (hcard : Fintype.card k = 3) (f : k →+* k) (x : k) : f x = x := by
  have hpow : x ^ 3 = x := by simpa [hcard] using FiniteField.pow_card x
  have hprod : x * (x - 1) * (x + 1) = 0 := by linear_combination hpow
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rw [h, map_zero]
    · have hx : x = 1 := sub_eq_zero.mp h
      rw [hx, map_one]
  · have hx : x = -1 := eq_neg_of_add_eq_zero_left h
    rw [hx, map_neg, map_one]

/-- In an actual field of cardinality three, minus one is not a square.
The proof uses the finite-field power identity, not an enumeration or a
replacement residue field. -/
theorem fieldCardThree_sq_ne_neg_one
    {k : Type} [Field k] [Fintype k] [CharP k 3]
    (hcard : Fintype.card k = 3) (x : k) : x ^ 2 ≠ -1 := by
  intro h
  have hx : x ≠ 0 := by
    intro hx0
    have hneg : (-1 : k) = 0 := by simpa [hx0] using h.symm
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0)) hneg
  have hsq : x ^ 2 = 1 := by
    simpa [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
  have hm : (-1 : k) = 1 := h.symm.trans hsq
  have htwo : (2 : k) = 0 := by linear_combination -hm
  have hthree : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have hone : (1 : k) = 0 := by linear_combination hthree - htwo
  exact one_ne_zero hone

#print axioms fieldCardThree_sq_ne_neg_one
#print axioms fieldCardThree_ringHom_apply

end K124.UnitaryNeighbors
