import GaussianAdditionalCandidate643
import GaussianAdditionalCandidate277036009
import GaussianPairCertificate

namespace K124

/-- The five actual shifted matrices have determinant prime to the given prime. -/
structure GaussianProbePrimeUnits62 (p : ℕ) : Prop where
  c4 : ¬ (p : ℤ) ∣ GaussianC4HeckeCertificate.original.det
  c8 : ¬ (p : ℤ) ∣ GaussianC8HeckeCertificate.original.det
  jplus : ¬ (p : ℤ) ∣ GaussianJplusHeckeCertificate.original.det
  jminus : ¬ (p : ℤ) ∣ GaussianJminusHeckeCertificate.original.det
  unitary : ¬ (p : ℤ) ∣ GaussianPair.original.det

private theorem notDvdOfResidue {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {r : ZMod p}
    (hResidue : (A.map fun z => (z : ZMod p)).det = r) (hr : r ≠ 0) :
    ¬ (p : ℤ) ∣ A.det := by
  intro hd
  apply hr
  rw [← hResidue, ← Int.cast_det]
  exact (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hd

theorem gaussianProbePrimeUnitsOfCandidate {p : ℕ} [Fact p.Prime]
    (h : p ∣ candidate ∨ p = 643 ∨ p = 277036009) : GaussianProbePrimeUnits62 p := by
  rcases h with hH | rfl | rfl
  · exact ⟨GaussianC4HeckeCertificate.determinantPrimeToCandidateDivisor hH,
      GaussianC8HeckeCertificate.determinantPrimeToCandidateDivisor hH,
      GaussianJplusHeckeCertificate.determinantPrimeToCandidateDivisor hH,
      GaussianJminusHeckeCertificate.determinantPrimeToCandidateDivisor hH,
      GaussianPair.determinantPrimeToCandidateDivisor hH⟩
  · exact ⟨notDvdOfResidue gaussianC4DetResidue643 (by decide),
      notDvdOfResidue gaussianC8DetResidue643 (by decide),
      notDvdOfResidue gaussianJplusDetResidue643 (by decide),
      notDvdOfResidue gaussianJminusDetResidue643 (by decide),
      notDvdOfResidue gaussianUnitaryDetResidue643 (by decide)⟩
  · exact ⟨notDvdOfResidue gaussianC4DetResidue277036009 (by decide),
      notDvdOfResidue gaussianC8DetResidue277036009 (by decide),
      notDvdOfResidue gaussianJplusDetResidue277036009 (by decide),
      notDvdOfResidue gaussianJminusDetResidue277036009 (by decide),
      notDvdOfResidue gaussianUnitaryDetResidue277036009 (by decide)⟩

#print axioms gaussianProbePrimeUnitsOfCandidate

end K124
