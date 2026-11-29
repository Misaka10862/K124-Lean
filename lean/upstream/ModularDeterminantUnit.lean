import MatrixLUCertificate

namespace K124

/-- An integral determinant that is a unit modulo M is prime to every
prime dividing M. This transfers the matrix certificate to the actual
candidate prime without factoring M. -/
theorem determinantNotDvdOfModularUnit {n m ℓ : ℕ} [Fact ℓ.Prime] (hm : ℓ ∣ m)
    (A : Matrix (Fin n) (Fin n) ℤ) (hu : IsUnit (A.map fun z => (z : ZMod m)).det) :
    ¬ (ℓ : ℤ) ∣ A.det := by
  have : Fact (1 < ℓ) := ⟨(Fact.out : ℓ.Prime).one_lt⟩
  rw [← Int.cast_det] at hu
  have hp := hu.map (ZMod.castHom hm (ZMod ℓ))
  rw [map_intCast] at hp
  intro hd
  have hz := (CharP.intCast_eq_zero_iff (ZMod ℓ) ℓ A.det).mpr hd
  rw [hz] at hp
  exact not_isUnit_zero hp

#print axioms determinantNotDvdOfModularUnit

end K124
