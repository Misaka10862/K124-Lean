import EisensteinRecoveredObstruction
import EisensteinRecoveryData

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

namespace K124.EisensteinRecovery

private theorem removeUnitaryScaling {ℓ u : ℕ} (hp : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (h : (ℓ : ℤ) ∣ (↑(2 ^ 550 * u : ℕ) : ℤ)) : ℓ ∣ u := by
  have hcop := ((Nat.coprime_primes hp Nat.prime_two).2 hℓ2).pow_right 550
  exact hcop.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp h)

/-- The actual q=2 matrix pencil supplies a divisor of the unitary factor
when its recovered operator and exact determinant have been identified. -/
theorem eisensteinUnitaryAtTwo {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hE : evaluation.det ≠ 0)
    (hRecovery : evaluation * EisensteinUnitaryCRT2.operator = (2 : ℤ) • action2)
    (hDet : EisensteinUnitaryCRT2.shifted.det = EisensteinUnitaryCRT2.expected)
    (a z : PadicAlgCl ℓ) (v : I → PadicAlgCl ℓ) (hv : v ≠ 0)
    (hB : (action2.map fun x => (x : PadicAlgCl ℓ)).mulVec v =
      ((2 : PadicAlgCl ℓ) ^ 122 * a) • (evaluation.map fun x => (x : PadicAlgCl ℓ)).mulVec v)
    (ha : a = (2 : PadicAlgCl ℓ) ^ 2 * (z + z⁻¹) + (2 - 1))
    (hTrace : ‖(z + 1 + z⁻¹) -
      (1 + (2 : PadicAlgCl ℓ) ^ 124 + ((2 : PadicAlgCl ℓ) ^ 124)⁻¹)‖ < 1) :
    ℓ ∣ u2 := by
  have h := eisensteinUnitaryDvdOfRecoveredSmallTrace 2 (by decide) evaluation action2
    EisensteinUnitaryCRT2.operator hRecovery hE a z v hv hB ha hTrace
  change (ℓ : ℤ) ∣ EisensteinUnitaryCRT2.shifted.det at h
  rw [hDet, EisensteinUnitaryCRT2.expected, shiftedDeterminantScalings.1] at h
  exact removeUnitaryScaling Fact.out hℓ2 h

/-- The corresponding result for the actual q=5 matrix pencil. -/
theorem eisensteinUnitaryAtFive {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hE : evaluation.det ≠ 0)
    (hRecovery : evaluation * EisensteinUnitaryCRT5.operator = (2 : ℤ) • action5)
    (hDet : EisensteinUnitaryCRT5.shifted.det = EisensteinUnitaryCRT5.expected)
    (a z : PadicAlgCl ℓ) (v : I → PadicAlgCl ℓ) (hv : v ≠ 0)
    (hB : (action5.map fun x => (x : PadicAlgCl ℓ)).mulVec v =
      ((5 : PadicAlgCl ℓ) ^ 122 * a) • (evaluation.map fun x => (x : PadicAlgCl ℓ)).mulVec v)
    (ha : a = (5 : PadicAlgCl ℓ) ^ 2 * (z + z⁻¹) + (5 - 1))
    (hTrace : ‖(z + 1 + z⁻¹) -
      (1 + (5 : PadicAlgCl ℓ) ^ 124 + ((5 : PadicAlgCl ℓ) ^ 124)⁻¹)‖ < 1) :
    ℓ ∣ u5 := by
  have h := eisensteinUnitaryDvdOfRecoveredSmallTrace 5 (by decide) evaluation action5
    EisensteinUnitaryCRT5.operator hRecovery hE a z v hv hB ha hTrace
  change (ℓ : ℤ) ∣ EisensteinUnitaryCRT5.shifted.det at h
  rw [hDet, EisensteinUnitaryCRT5.expected, shiftedDeterminantScalings.2] at h
  exact removeUnitaryScaling Fact.out hℓ2 h

#print axioms eisensteinUnitaryAtTwo
#print axioms eisensteinUnitaryAtFive

end K124.EisensteinRecovery
