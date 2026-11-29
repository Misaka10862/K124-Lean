import RaisedLevelFourierSpan
import GaussianOddCharacters
import GaussianC4Fourier
import GaussianC8Fourier
import GaussianJplusFourier
import GaussianSelmerComparison
import TypeIIQuadraticTwistAtProbe

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace K124

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V.Af

open private traceConjugateFinThree from AdmissibleClassicalTrace

/-- The three concrete spaces identified by the Gaussian eta bases. -/
def GaussianClassicalFourierSpans62 : Prop :=
  CuspSpaceFourierSpanAt (k := 125) (gaussianChiFour (by decide : 4 ∣ 8))
    (3 * 122) GaussianC4Fourier.basis ∧
  CuspSpaceFourierSpanAt (k := 125) gaussianChiMinusEight (3 * 123) GaussianC8Fourier.basis ∧
  CuspSpaceFourierSpanAt (k := 63) (gaussianChiFour (by decide : 4 ∣ 16))
    (3 * 121) GaussianJplusFourier.basis

private theorem coprimeThreeEight : IsCoprime (3 : ℤ) 8 := ⟨3, -1, by norm_num⟩
private theorem coprimeThreeSixteen : IsCoprime (3 : ℤ) 16 := ⟨11, -2, by norm_num⟩

/-- The low-conductor newform after a quadratic twist determines one of
the two actual classical Type II spectra at the Gaussian probe. -/
theorem gaussianTypeIISpectralTraceOfTwistAtThree62
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω] {ℓ n : ℕ} [Fact ℓ.Prime]
    (hne : 3 ≠ ℓ) (ι : Qbar ℓ ≃+* ℂ)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hCont : Continuous W) (hIrr : IsIrr W)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (A : ValuationSubring Ω) (hA : A.valuation (3 : Ω) < 1)
    (σ : G K Ω) (hσ : IsFrob A (3 ^ 2) σ)
    (κ : G ℚ Ω →* (Qbar ℓ)ˣ) (hContκ : Continuous κ) (hκ : ∀ s, κ s ^ 2 = 1)
    (hUnramκ : ∀ s ∈ Ine (F := ℚ) A, κ s = 1)
    (g : Newform 125) (hAttach : g.Att ι (tw (tw W κ) (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))))
    (hLevel : g.M ∣ 8) (hTables : GaussianClassicalFourierSpans62)
    (E B : Matrix (Fin n) (Fin n) ℤ) (t : Qbar ℓ)
    (hTrace : t = 1 + (W (σ.restrictScalars ℚ)).val.trace) :
    GaussianSpectralTrace (Qbar ℓ) E B t := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let χ := DirichletCharacter.changeLevel hLevel g.χ
  have hOdd : χ.Odd := oddNewformCharacterAtDivisibleLevel g hLevel (by decide)
  have hGood : ¬ 3 ∣ g.M := fun h => (by decide : ¬ 3 ∣ 8) (h.trans hLevel)
  have hVal : g.χ (3 : ZMod g.M) = χ 3 := by
    have h := newformCharValueOfDivisibleLevel g hLevel 3 coprimeThreeEight
    push_cast at h
    exact h
  have hSq : g.χ (3 : ZMod g.M) ^ 2 = 1 := by
    rw [hVal]
    exact (levelEightCharacterAtProbe χ).2
  have ht := hTrace.trans (typeIITraceOfQuadraticTwistAtInertProbe (q := 3) (e := 62)
    (by decide) hne ι W hCont hIrr hDet A hA σ hσ κ hContκ hκ hUnramκ g hAttach hGood hSq)
  rcases gaussianLevelEightOddCharacterCases χ hOdd with hFour | hEight
  · have hχThree : g.χ (3 : ZMod g.M) = -1 := by
      rw [hVal, hFour, gaussianChiFourAtThreeModEight]
    have hspan := newformFourierSpanOfDivisibleLevel g hLevel hFour hTables.1
    obtain ⟨v, hv, hev⟩ := eigenvectorOfNewformFourierSpan ι g Nat.prime_three hGood (-1)
      (by simpa only [Nat.cast_ofNat, Int.cast_neg, Int.cast_one] using hχThree) (by decide)
      GaussianC4Fourier.basis GaussianC4HeckeCertificate.heckeMatrix
      GaussianC4Fourier.determinantOne GaussianC4Fourier.heckeRowsAt3 hspan
    exact GaussianSpectralTrace.typeIIFour (ι.symm (g.a 3)) v hv hev
      (by simpa only [Nat.cast_ofNat, hχThree, map_neg, map_one, ← pow_mul] using ht)
  · have hχThree : g.χ (3 : ZMod g.M) = 1 := by
      rw [hVal, hEight, gaussianChiMinusEightAtThree]
    have hspan := newformFourierSpanOfDivisibleLevel g hLevel hEight hTables.2.1
    obtain ⟨v, hv, hev⟩ := eigenvectorOfNewformFourierSpan ι g Nat.prime_three hGood 1
      (by simpa only [Nat.cast_ofNat, Int.cast_one] using hχThree) (by decide)
      GaussianC8Fourier.basis GaussianC8HeckeCertificate.heckeMatrix
      GaussianC8Fourier.determinantOne GaussianC8Fourier.heckeRowsAt3 hspan
    exact GaussianSpectralTrace.typeIIEight (ι.symm (g.a 3)) v hv hev
      (by simpa only [Nat.cast_ofNat, hχThree, map_one, ← pow_mul] using ht)

/-- The exact conductor reduction still needed for the Gaussian Type II
admissibility data. The twist is unramified at every probe over three. -/
def GaussianTypeIIReducedAttachment62 (Ω : Type) [Field Ω] [Algebra ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) : Prop :=
  ∀ (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (f : Newform 125),
    IsIrr W → f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))) → Level ℓ 8 ![(62 : ℤ), -62] W →
    IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W) →
    ∃ (κ : G ℚ Ω →* (Qbar ℓ)ˣ) (g : Newform 125),
      Continuous κ ∧ (∀ s, κ s ^ 2 = 1) ∧
      (∀ A : ValuationSubring Ω, A.valuation (3 : Ω) < 1 → ∀ s ∈ Ine (F := ℚ) A, κ s = 1) ∧
      g.Att ι (tw (tw W κ) (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))) ∧ g.M ∣ 8

theorem gaussianTypeIISpectralTraceAtThree62
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω] {ℓ n : ℕ} [Fact ℓ.Prime]
    (hne : 3 ≠ ℓ) (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (hAdm : UpperTheory.V.Z.Win.Dn.Adm2A ι 62 8 ρ)
    (A : ValuationSubring Ω) (hA : A.valuation (3 : Ω) < 1)
    (σ : G K Ω) (hσ : IsFrob A (3 ^ 2) σ) (hReduce : GaussianTypeIIReducedAttachment62 Ω ι)
    (hTables : GaussianClassicalFourierSpans62) (E B : Matrix (Fin n) (Fin n) ℤ) :
    GaussianSpectralTrace (Qbar ℓ) E B (ρ σ).val.trace := by
  rcases hAdm with ⟨W, hIrr, ⟨⟨f, hf⟩, _⟩, hL, hD, g, hg⟩
  obtain ⟨κ, f', hκc, hκ, hκu, hf', hLevel⟩ := hReduce W f hIrr hf hL hD
  have ht := congrArg Matrix.trace (hg σ)
  rw [traceConjugateFinThree] at ht
  have hTrace : (ρ σ).val.trace = 1 + (W (σ.restrictScalars ℚ)).val.trace := by
    rw [ht]
    simp [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  exact gaussianTypeIISpectralTraceOfTwistAtThree62 hne ι W hL.cont hIrr hD A hA σ hσ
    κ hκc hκ (hκu A hA) f' hf' hLevel hTables E B _ hTrace

/-- The actual weight-63 adjoint newform, raised to sixteen, enters the
specified Hecke eigenspace. The Frobenius comparison supplies the trace. -/
theorem gaussianAdjointSpectralTraceOfNewform62 {ℓ n : ℕ} [Fact ℓ.Prime]
    (ι : Qbar ℓ ≃+* ℂ) (f : Newform 63) (hLevel : f.M ∣ 16) (hFour : f.χ.FactorsThrough 4)
    (hTables : GaussianClassicalFourierSpans62) (E B : Matrix (Fin n) (Fin n) ℤ) (t : Qbar ℓ)
    (hTrace : t = ((ι.symm (f.a 3)) ^ 2 / ((-1 : Qbar ℓ) * (3 : Qbar ℓ) ^ 62) - 2) ^ 2 - 1) :
    GaussianSpectralTrace (Qbar ℓ) E B t := by
  let χ := DirichletCharacter.changeLevel hLevel f.χ
  have hFac : χ.FactorsThrough 4 := by
    obtain ⟨hd, ψ, hψ⟩ := hFour
    refine ⟨hd.trans hLevel, ψ, ?_⟩
    change DirichletCharacter.changeLevel hLevel f.χ = _
    rw [hψ]
    exact (DirichletCharacter.changeLevel_trans ψ hd hLevel).symm
  have hχ := gaussianLevelSixteenOddCharacter χ (oddNewformCharacterAtDivisibleLevel f hLevel (by decide)) hFac
  have hGood : ¬ 3 ∣ f.M := fun h => (by decide : ¬ 3 ∣ 16) (h.trans hLevel)
  have hAtThree : f.χ (3 : ZMod f.M) = -1 := by
    have h := newformCharValueOfDivisibleLevel f hLevel 3 coprimeThreeSixteen
    push_cast at h
    exact h.trans (oddCharacterFromFourAtProbe χ (oddNewformCharacterAtDivisibleLevel f hLevel (by decide)) hFac)
  have hspan := newformFourierSpanOfDivisibleLevel f hLevel hχ hTables.2.2
  obtain ⟨v, hv, he⟩ := eigenvectorOfNewformFourierSpan ι f Nat.prime_three hGood (-1)
    (by simpa only [Nat.cast_ofNat, Int.cast_neg, Int.cast_one] using hAtThree) (by decide)
    GaussianJplusFourier.basis GaussianJplusHeckeCertificate.heckeMatrix
    GaussianJplusFourier.determinantOne GaussianJplusFourier.heckeRowsAt3 hspan
  exact GaussianSpectralTrace.adjoint (ι.symm (f.a 3)) v hv he hTrace

/-- Squared ratios in the adjoint Satake parameter determine the trace
using the same eigenvalue and determinant as the actual Hecke form. -/
theorem gaussianAdjointSpectralTraceOfRoots62 {ℓ n : ℕ} [Fact ℓ.Prime]
    (ι : Qbar ℓ ≃+* ℂ) (f : Newform 63) (hLevel : f.M ∣ 16) (hFour : f.χ.FactorsThrough 4)
    (hTables : GaussianClassicalFourierSpans62) (E B : Matrix (Fin n) (Fin n) ℤ) (t : Qbar ℓ)
    (x y : Qbar ℓ) (hSum : x + y = ι.symm (f.a 3))
    (hProduct : x * y = (-1 : Qbar ℓ) * (3 : Qbar ℓ) ^ 62)
    (hTrace : t = 1 + (x / y) ^ 2 + (y / x) ^ 2) :
    GaussianSpectralTrace (Qbar ℓ) E B t := by
  have hxy : x * y ≠ 0 := by rw [hProduct]; norm_num
  have hx := (mul_ne_zero_iff.mp hxy).1
  have hy := (mul_ne_zero_iff.mp hxy).2
  apply gaussianAdjointSpectralTraceOfNewform62 ι f hLevel hFour hTables E B t
  rw [hTrace, ← hSum, ← hProduct]
  field_simp [hx, hy] <;> ring

#print axioms gaussianTypeIISpectralTraceAtThree62
#print axioms gaussianAdjointSpectralTraceOfNewform62
#print axioms gaussianAdjointSpectralTraceOfRoots62

end K124
