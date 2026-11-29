import EisensteinUnitaryTraceObstruction
import EisensteinRecoveryRank
import EisensteinRecoveryExact2
import EisensteinRecoveryExact5

namespace K124.EisensteinRecovery

/-- At q=2 the matrix recovery and evaluation rank are certified. -/
theorem eisensteinCertifiedUnitaryAtTwo {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hDet : EisensteinUnitaryCRT2.shifted.det = EisensteinUnitaryCRT2.expected)
    (a z : PadicAlgCl ℓ) (v : I → PadicAlgCl ℓ) (hv : v ≠ 0)
    (hB : (action2.map fun x => (x : PadicAlgCl ℓ)).mulVec v =
      ((2 : PadicAlgCl ℓ) ^ 122 * a) • (evaluation.map fun x => (x : PadicAlgCl ℓ)).mulVec v)
    (ha : a = (2 : PadicAlgCl ℓ) ^ 2 * (z + z⁻¹) + (2 - 1))
    (hTrace : ‖(z + 1 + z⁻¹) -
      (1 + (2 : PadicAlgCl ℓ) ^ 124 + ((2 : PadicAlgCl ℓ) ^ 124)⁻¹)‖ < 1) :
    ℓ ∣ u2 :=
  eisensteinUnitaryAtTwo hℓ2 evaluationDeterminantNonzero recovery2 hDet a z v hv hB ha hTrace

/-- At q=5 the matrix recovery and evaluation rank are certified. -/
theorem eisensteinCertifiedUnitaryAtFive {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hDet : EisensteinUnitaryCRT5.shifted.det = EisensteinUnitaryCRT5.expected)
    (a z : PadicAlgCl ℓ) (v : I → PadicAlgCl ℓ) (hv : v ≠ 0)
    (hB : (action5.map fun x => (x : PadicAlgCl ℓ)).mulVec v =
      ((5 : PadicAlgCl ℓ) ^ 122 * a) • (evaluation.map fun x => (x : PadicAlgCl ℓ)).mulVec v)
    (ha : a = (5 : PadicAlgCl ℓ) ^ 2 * (z + z⁻¹) + (5 - 1))
    (hTrace : ‖(z + 1 + z⁻¹) -
      (1 + (5 : PadicAlgCl ℓ) ^ 124 + ((5 : PadicAlgCl ℓ) ^ 124)⁻¹)‖ < 1) :
    ℓ ∣ u5 :=
  eisensteinUnitaryAtFive hℓ2 evaluationDeterminantNonzero recovery5 hDet a z v hv hB ha hTrace

#print axioms eisensteinCertifiedUnitaryAtTwo
#print axioms eisensteinCertifiedUnitaryAtFive

end K124.EisensteinRecovery
