import RankTwoScaledRoots

namespace K124

open Polynomial

private theorem linearPair {F : Type*} [Field F] (a b : F) :
    (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  rw [C_add, C_mul]
  ring

private theorem quadraticCoefficients {F : Type*} [Field F] {a b c d : F}
    (h : X ^ 2 - C a * X + C b = X ^ 2 - C c * X + C d) : a = c ∧ b = d := by
  constructor
  · have hOne := congrArg (fun P : F[X] => P.coeff 1) h
    simpa [coeff_add, coeff_sub, coeff_mul_X, coeff_X_pow] using hOne
  · have hZero := congrArg (fun P : F[X] => P.coeff 0) h
    simpa [coeff_add, coeff_sub, coeff_mul_X, coeff_X_pow] using hZero

/-- Compare the geometric Frobenius polynomial with the polynomial after
the scalar twist. The twist multiplies trace by the scale and determinant
by its square. -/
theorem normalizedRankTwoHeckeData {F : Type*} [Field F]
    (A : Matrix (Fin 2) (Fin 2) F) (B : Multiset F) (x a η : F) (hx : x ≠ 0)
    (hFrob : A.charpoly = (B.map fun b => X - C b).prod)
    (hHecke : (B.map fun b => X - C (x * b)).prod =
      X ^ 2 - C a * X + C (η * x ^ 2)) :
    x * A.trace = a ∧ A.det = η := by
  have hCard := congrArg natDegree hFrob
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    natDegree_multiset_prod_X_sub_C_eq_card] at hCard
  obtain ⟨b, c, rfl⟩ := Multiset.card_eq_two.mp hCard.symm
  have h1 : A.trace = b + c ∧ A.det = b * c :=
    quadraticCoefficients (by simpa [Matrix.charpoly_fin_two, linearPair] using hFrob)
  have h2 : x * b + x * c = a ∧ (x * b) * (x * c) = η * x ^ 2 :=
    quadraticCoefficients (by
      change ((Multiset.map (fun z => X - C (x * z)) (b ::ₘ {c})).prod = _) at hHecke
      simpa only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, linearPair] using hHecke)
  constructor
  · rw [h1.1, mul_add, h2.1]
  · apply mul_right_cancel₀ (pow_ne_zero 2 hx)
    calc
      A.det * x ^ 2 = (x * b) * (x * c) := by rw [h1.2]; ring
      _ = η * x ^ 2 := h2.2

#print axioms normalizedRankTwoHeckeData

end K124
