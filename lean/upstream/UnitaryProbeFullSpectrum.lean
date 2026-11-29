import UnitaryProbeNegativeSpectrum
import UnitaryHeckeConjugation
import HeckeAction2FastRowsExact
import HeckeAction3FastRowsExact
import HeckeAction5FastRowsExact

/-! Spectral certificates from full-level eigenvectors separated from their conjugates. -/

namespace K124.UnitaryNeighbors

open NumberField InfinitePlace UnitaryPolynomial
open UpperTheory.V

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def inertProbeEigenvalue (q : ℕ) (z : ℂ) : ℂ :=
  (q : ℂ)^2 * (z + z⁻¹) + ((q : ℂ) - 1)

theorem Probe2.spectralTrace62_of_fullEigenvector {F : Type*} [Field F] (ι : F ≃+* ℂ)
    (w : {v : InfinitePlace (Kstar 3) // IsComplex v})
    (f : polynomialLevelForms (Kstar 3) w.val 60) (z : ℂˣ) (t : F)
    (hDistinct : f ≠ polynomialLevelConjugation (Kstar 3) w.val 60
      (eisensteinLowRankUnitaryClassSet w 3 le_rfl) f)
    (hEigen : Probe2.hecke62 w.val f = inertProbeEigenvalue 2 z • f)
    (hTrace : ι t = (z : ℂ) + 1 + (↑(z⁻¹) : ℂ)) : EisensteinSpectralTraceAtTwo F t := by
  let a := inertProbeEigenvalue 2 z
  obtain ⟨u, hu, hEig⟩ := storedRightCosetHecke_negativeEigenvector
    eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj 2 Nat.prime_two.ne_zero
    w.val Probe2.table Probe2.unitaryNumerators (eisensteinProbeIdeal_prime 2 (.inl rfl))
    (eisensteinProbe_hasWittBasis 2 (.inl rfl)) Probe2.distinctCosets Probe2.localHecke_exhaustive
    (eisensteinLowRankUnitaryClassSet w 3 le_rfl) Probe2.exhaustivePairing Probe2.matchedConjugates
    f a hDistinct hEigen
  have hT : ι t = (z : ℂ) + 1 + (z : ℂ)⁻¹ := by
    simpa only [Units.val_inv_eq_inv_val] using hTrace
  have h : EisensteinSpectralTraceAtTwo ℂ (ι t) :=
    Probe2.spectralTrace62_of_negativeEigenvector w StoredActionRows2.entries
      (f := u) hu (a := a) (z := (z : ℂ)) hEig rfl hT
  simpa only [RingEquiv.symm_apply_apply] using mapEisensteinSpectralTrace ι.symm h

theorem Probe3.spectralTrace62_of_fullEigenvector {F : Type*} [Field F] (ι : F ≃+* ℂ)
    (w : {v : InfinitePlace GaussianField // IsComplex v})
    (f : polynomialLevelForms GaussianField w.val 60) (z : ℂˣ) (t : F)
    (hDistinct : f ≠ polynomialLevelConjugation GaussianField w.val 60
      (gaussianLowRankUnitaryClassSet w 3 le_rfl) f)
    (hEigen : Probe3.hecke62 w.val f = inertProbeEigenvalue 3 z • f)
    (hTrace : ι t = (z : ℂ) + 1 + (↑(z⁻¹) : ℂ)) :
    GaussianSpectralTrace F GaussianPair.evaluation GaussianPair.action t := by
  let a := inertProbeEigenvalue 3 z
  obtain ⟨u, hu, hEig⟩ := storedRightCosetHecke_negativeEigenvector
    gaussianIntegerCoordinates gaussianIntegerCoordinates_conj 3 Nat.prime_three.ne_zero
    w.val Probe3.table Probe3.unitaryNumerators gaussianProbeIdeal_prime gaussianProbe_hasWittBasis
    Probe3.distinctCosets Probe3.localHecke_exhaustive (gaussianLowRankUnitaryClassSet w 3 le_rfl)
    Probe3.exhaustivePairing Probe3.matchedConjugates f a hDistinct hEigen
  have hT : ι t = (z : ℂ) + 1 + (z : ℂ)⁻¹ := by
    simpa only [Units.val_inv_eq_inv_val] using hTrace
  have h : GaussianSpectralTrace ℂ GaussianPair.evaluation GaussianPair.action (ι t) :=
    Probe3.spectralTrace62_of_negativeEigenvector w StoredActionRows3.entries
      (f := u) hu (a := a) (z := (z : ℂ)) hEig rfl hT
  simpa only [RingEquiv.symm_apply_apply] using mapGaussianSpectralTrace ι.symm h

theorem Probe5.spectralTrace62_of_fullEigenvector {F : Type*} [Field F] (ι : F ≃+* ℂ)
    (w : {v : InfinitePlace (Kstar 3) // IsComplex v})
    (f : polynomialLevelForms (Kstar 3) w.val 60) (z : ℂˣ) (t : F)
    (hDistinct : f ≠ polynomialLevelConjugation (Kstar 3) w.val 60
      (eisensteinLowRankUnitaryClassSet w 3 le_rfl) f)
    (hEigen : Probe5.hecke62 w.val f = inertProbeEigenvalue 5 z • f)
    (hTrace : ι t = (z : ℂ) + 1 + (↑(z⁻¹) : ℂ)) : EisensteinSpectralTraceAtFive F t := by
  let a := inertProbeEigenvalue 5 z
  obtain ⟨u, hu, hEig⟩ := storedRightCosetHecke_negativeEigenvector
    eisensteinIntegerCoordinates eisensteinIntegerCoordinates_conj 5 Nat.prime_five.ne_zero
    w.val Probe5.table Probe5.unitaryNumerators (eisensteinProbeIdeal_prime 5 (.inr rfl))
    (eisensteinProbe_hasWittBasis 5 (.inr rfl)) Probe5.distinctCosets Probe5.localHecke_exhaustive
    (eisensteinLowRankUnitaryClassSet w 3 le_rfl) Probe5.exhaustivePairing Probe5.matchedConjugates
    f a hDistinct hEigen
  have hT : ι t = (z : ℂ) + 1 + (z : ℂ)⁻¹ := by
    simpa only [Units.val_inv_eq_inv_val] using hTrace
  have h : EisensteinSpectralTraceAtFive ℂ (ι t) :=
    Probe5.spectralTrace62_of_negativeEigenvector w StoredActionRows5.entries
      (f := u) hu (a := a) (z := (z : ℂ)) hEig rfl hT
  simpa only [RingEquiv.symm_apply_apply] using mapEisensteinSpectralTrace ι.symm h

#print axioms Probe2.spectralTrace62_of_fullEigenvector
#print axioms Probe3.spectralTrace62_of_fullEigenvector
#print axioms Probe5.spectralTrace62_of_fullEigenvector

end

end K124.UnitaryNeighbors
