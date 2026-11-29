import TypeIIActualFrobenius
import ClassicalProbeCharacters
import ClassicalNewformEigenvector
import Eisenstein125Fourier
import EisensteinProbeObstructions

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace K124

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V.Af

/-- The conductor comparison needed for the Eisenstein Type II witnesses. -/
def EisensteinTypeIILevelBound62 (Ω : Type) [Field Ω] [Algebra ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) : Prop :=
  ∀ (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (f : Newform 125),
    IsIrr W → f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))) →
    Level ℓ 6 ![(62 : ℤ), -62] W →
    IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W) → f.M ∣ 3

/-- The actual Fourier table spans the coefficients used by both Type II
probe checks, up to the first 200 coefficients of the weight-125 form. -/
def Eisenstein125FourierSpan : Prop :=
  ∀ (f : Newform 125), f.M = 3 →
    ∃ v : Fin 40 → ℂ, ∀ n ≤ 5 * 40, f.a n = evaluateFourier Eisenstein125Fourier.basis v n

private theorem eigenvectorAndTypeIITrace
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω]
    {q ℓ : ℕ} [Fact q.Prime] [Fact ℓ.Prime] (hq : q = 2 ∨ q = 5) (hne : q ≠ ℓ)
    (ι : Qbar ℓ ≃+* ℂ) (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (hAdm : UpperTheory.V.Z.Win.Dn.Adm2A ι 62 6 ρ)
    (A : ValuationSubring Ω) (hA : A.valuation (q : Ω) < 1)
    (σ : G K Ω) (hσ : IsFrob A (q ^ 2) σ)
    (T : Matrix (Fin 40) (Fin 40) ℤ)
    (hRows : firstFourierRows Eisenstein125Fourier.basis * T =
      heckeFourierRows q 124 (-1) Eisenstein125Fourier.basis)
    (hLevel : EisensteinTypeIILevelBound62 Ω ι) (hSpan : Eisenstein125FourierSpan) :
    ∃ (a : Qbar ℓ) (v : Fin 40 → Qbar ℓ), v ≠ 0 ∧
      (T.map fun z => (z : Qbar ℓ)).mulVec v = a • v ∧
      (ρ σ).val.trace = 1 + (a ^ 2 - 2 * (-1 : Qbar ℓ) * (q : Qbar ℓ) ^ 124) / (q : Qbar ℓ) ^ 124 := by
  obtain ⟨W, f, hIrr, hAtt, hLev, hDet, hTrace⟩ :=
    admissibleTypeIIActualFrob (e := 62) (by decide) hne ι ρ hAdm A hA σ hσ
  have hLevelThree := oddNewformLevelThree f (by decide) (hLevel W f hIrr hAtt hLev hDet)
  have hGood : ¬ q ∣ f.M := by
    rw [hLevelThree]
    rcases hq with rfl | rfl <;> decide
  have hMinus : (q : ZMod f.M) = -1 := by
    rw [hLevelThree]
    rcases hq with rfl | rfl <;> decide
  have hChar : f.χ (q : ZMod f.M) = -1 := by
    rw [hMinus]
    exact oddNewformNebentypus f (by decide)
  have hQuadratic : f.χ (q : ZMod f.M) ^ 2 = 1 := by rw [hChar]; norm_num
  obtain ⟨v, hv⟩ := hSpan f hLevelThree
  have hBound : q * 40 ≤ 5 * 40 := by omega
  have hSpanQ : ∃ v : Fin 40 → ℂ, ∀ n ≤ q * 40, f.a n = evaluateFourier Eisenstein125Fourier.basis v n :=
    ⟨v, fun n hn => hv n (hn.trans hBound)⟩
  obtain ⟨x, hx, hEig⟩ := eigenvectorOfNewformFourierSpan ι f (Fact.out : q.Prime) hGood
    (-1) (by simpa only [Int.cast_neg, Int.cast_one] using hChar) (by decide)
    Eisenstein125Fourier.basis T Eisenstein125Fourier.determinantOne hRows hSpanQ
  refine ⟨ι.symm (f.a q), x, hx, hEig, ?_⟩
  simpa only [hChar, map_neg, map_one, ← pow_mul] using hTrace hGood hQuadratic

theorem eisensteinTypeIISpectrumAtTwo62
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hne : 2 ≠ ℓ)
    (ι : Qbar ℓ ≃+* ℂ) (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (hAdm : UpperTheory.V.Z.Win.Dn.Adm2A ι 62 6 ρ)
    (A : ValuationSubring Ω) (hA : A.valuation (2 : Ω) < 1)
    (σ : G K Ω) (hσ : IsFrob A (2 ^ 2) σ)
    (hLevel : EisensteinTypeIILevelBound62 Ω ι) (hSpan : Eisenstein125FourierSpan) :
    EisensteinSpectralTraceAtTwo (Qbar ℓ) (ρ σ).val.trace := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, v, hv, hEig, hTrace⟩ := eigenvectorAndTypeIITrace (Or.inl rfl) hne ι ρ
    hAdm A hA σ hσ EisensteinProbe2TypeII.T Eisenstein125Fourier.heckeRowsAt2 hLevel hSpan
  exact EisensteinSpectralTrace.typeII a v hv hEig hTrace

theorem eisensteinTypeIISpectrumAtFive62
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hne : 5 ≠ ℓ)
    (ι : Qbar ℓ ≃+* ℂ) (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (hAdm : UpperTheory.V.Z.Win.Dn.Adm2A ι 62 6 ρ)
    (A : ValuationSubring Ω) (hA : A.valuation (5 : Ω) < 1)
    (σ : G K Ω) (hσ : IsFrob A (5 ^ 2) σ)
    (hLevel : EisensteinTypeIILevelBound62 Ω ι) (hSpan : Eisenstein125FourierSpan) :
    EisensteinSpectralTraceAtFive (Qbar ℓ) (ρ σ).val.trace := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨a, v, hv, hEig, hTrace⟩ := eigenvectorAndTypeIITrace (Or.inr rfl) hne ι ρ
    hAdm A hA σ hσ EisensteinProbe5TypeII.T Eisenstein125Fourier.heckeRowsAt5 hLevel hSpan
  exact EisensteinSpectralTrace.typeII a v hv hEig hTrace

#print axioms eisensteinTypeIISpectrumAtTwo62
#print axioms eisensteinTypeIISpectrumAtFive62

end K124
