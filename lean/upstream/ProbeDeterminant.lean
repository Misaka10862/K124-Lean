import DetectionBridge
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.PadicNumbers

namespace K124

private theorem certificatePrime {ℓ : ℕ} (h : ℓ.Prime) : IsPrime ℓ :=
  ⟨h.two_le, fun _ hd => (Nat.dvd_prime h).mp hd⟩

/-- A residual kernel vector over a characteristic-ℓ field forces divisibility
of the integral determinant, including when the residue field is extended. -/
theorem determinantDvdOfResidualKernel
    {n ℓ : ℕ} {F : Type*} [Field F] [CharP F ℓ]
    (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → F) (hv : v ≠ 0)
    (hker : (A.map fun x => (x : F)).mulVec v = 0) : (ℓ : ℤ) ∣ A.det := by
  let B : Matrix (Fin n) (Fin n) F := A.map fun x => (x : F)
  change B.mulVec v = 0 at hker
  have hB : B.det = 0 := by
    by_contra hne
    have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hne)
    have hi : Function.Injective B.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hu
    exact hv (hi (by simpa using hker))
  exact (CharP.intCast_eq_zero_iff F ℓ A.det).mp ((Int.cast_det A).trans hB)

/-- A Gaussian determinant with a certified residue has no residual kernel at
a prime dividing the candidate. -/
theorem gaussianDeterminantExcludesResidualKernel
    {n ℓ r : ℕ} {F : Type*} [Field F] [CharP F ℓ]
    (hprime : ℓ.Prime) (hH : ℓ ∣ candidate) (hr : r ∈ gaussianResidues)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hresidue : A.det % (candidate : ℤ) = (r : ℤ))
    (v : Fin n → F) (hker : (A.map fun x => (x : F)).mulVec v = 0) :
    v = 0 := by
  by_contra hv
  exact gaussianDeterminantNotDvd (certificatePrime hprime) hH hr hresidue
    (determinantDvdOfResidualKernel A v hv hker)

/-- The Gaussian integer determinant with its recorded residue is a p-adic unit. -/
theorem gaussianDeterminantNormOne {ℓ r : ℕ} [Fact ℓ.Prime] {determinant : ℤ}
    (hH : ℓ ∣ candidate) (hr : r ∈ gaussianResidues)
    (hresidue : determinant % (candidate : ℤ) = (r : ℤ)) :
    ‖(determinant : ℚ_[ℓ])‖ = 1 := by
  have hnot :=
    gaussianDeterminantNotDvd (certificatePrime (Fact.out : ℓ.Prime)) hH hr hresidue
  exact le_antisymm (Padic.norm_int_le_one determinant)
    (le_of_not_gt fun h => hnot (Padic.norm_intCast_lt_one_iff.mp h))

#print axioms determinantDvdOfResidualKernel
#print axioms gaussianDeterminantExcludesResidualKernel
#print axioms gaussianDeterminantNormOne

end K124
