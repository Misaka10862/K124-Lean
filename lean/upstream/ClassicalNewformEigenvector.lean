import FourierMatrix
import SpectralScalarTransport
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.Newform

namespace K124

open UpperTheory.V.Af

/-- A newform in a specified Fourier span gives the integral Hecke eigenvector
over the coefficient field used by the Selmer test. The eigenvalue equation
comes from the upstream newform at the actual probe prime. -/
theorem eigenvectorOfNewformFourierSpan {d k : ℕ} {F : Type*} [Field F]
    (ι : F ≃+* ℂ) (f : Newform k) {q : ℕ} (hq : q.Prime) (hGood : ¬ q ∣ f.M)
    (χ : ℤ) (hChar : f.χ (q : ZMod f.M) = (χ : ℂ)) (hd : 0 < d)
    (basis : ℕ → Fin d → ℤ) (T : Matrix (Fin d) (Fin d) ℤ)
    (hDet : (firstFourierRows basis).det = 1)
    (hRows : firstFourierRows basis * T = heckeFourierRows q (k - 1) χ basis)
    (hSpan : ∃ v : Fin d → ℂ, ∀ n ≤ q * d, f.a n = evaluateFourier basis v n) :
    ∃ v : Fin d → F, v ≠ 0 ∧
      (T.map fun x => (x : F)).mulVec v = (ι.symm (f.a q)) • v := by
  have hEig (i : Fin d) :
      heckeCoefficient q (k - 1) (χ : ℂ) f.a (i.val + 1) = f.a q * f.a (i.val + 1) := by
    have h := f.eig q hq hGood (i.val + 1) (by omega)
    simpa only [heckeCoefficient, Newform.a, hChar] using h
  obtain ⟨v, hv, he⟩ := eigenvectorOfFourierSpan q (k - 1) χ hq.pos hd basis T
    hDet hRows f.a (f.a q) f.one hEig hSpan
  exact heckeEigenvectorUnderRingEquiv ι.symm T (f.a q) v hv he

#print axioms eigenvectorOfNewformFourierSpan

end K124
