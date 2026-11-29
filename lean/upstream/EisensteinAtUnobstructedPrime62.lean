import CyclotomicClassEigenvectorAboveFive
import ThreeProbeExactReplay62
import WeightAboveFive62

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.HV
  UpperTheory.V.Base UpperTheory.V.Z.J UpperTheory.V.SmallClassNumbers

private theorem eisensteinStrictProbeAboveFive
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hFive : 5 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (ι : Qbar ℓ ≃+* ℂ) (q : ℕ) (hq : q ∈ ({2, 5} : Set ℕ))
    (w : HeightOneSpectrum (𝓞 (Kstar 3))) [w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (A : ValuationSubring Ω) (σ : G (Kstar 3) Ω)
    (hl : (ℓ : 𝓞 (Kstar 3)) ∉ w.asIdeal) (hA : IsPlaceOver A w)
    (hσ : IsFrob A (normV w) σ) (hnonzero : ¬ Vanish Ω ℓ c 62) :
    ∃ ρ : G (Kstar 3) Ω →* GL (Fin 3) (Qbar ℓ),
      (Adm3U_s ι 62 2 ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι 62 6 ρ) ∧
      ‖(ρ σ).val.trace - (1 + (q : Qbar ℓ) ^ 124 + ((q : Qbar ℓ) ^ 124)⁻¹)‖ < 1 := by
  obtain ⟨ρ, hadm, ht⟩ := smallTraceWitnessOfStrictSelmerClass pointwise Ω (Kstar 3) c hc 62
    (gd Ω ℓ 62 (by decide) (by decide) (Nat.le_of_lt hFive) (weightConditionAboveFive62 Fact.out hFive))
    ι σ hnonzero
  refine ⟨ρ, ?_, ?_⟩
  · have hM : 2 * (discr (Kstar 3)).natAbs = 6 := calc
      _ = 2 * (-((3 : ℕ) : ℤ)).natAbs := by rw [(kstar 3 Nat.prime_three (by decide)).1]
      _ = _ := by decide
    simpa only [hM] using hadm
  · rw [targetTraceAtInertProbe Ω (Kstar 3) c 62 q w A σ hl hA hσ
      (eisensteinKstarProbeNorm q hq w)] at ht
    exact ht

/-- A single Eisenstein probe rules out every coefficient prime above
five that does not divide the corresponding exact obstruction. -/
theorem strictSelmerVanishing62AtUnobstructedPrime
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hFive : 5 < ℓ)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ) (spectra : ProbeSpectra62 Ω ι)
    (hOb : ¬ ℓ ∣ obstruction2 ∨ ¬ ℓ ∣ obstruction5) : Vanish Ω ℓ c 62 := by
  have hp : ℓ.Prime := Fact.out
  have hne : ℓ ≠ 2 := by omega
  by_contra hnonzero
  rcases hOb with hTwo | hProbe5
  · obtain ⟨w, A, σ, hw, hl, hA, hσ⟩ :=
      existsArithmeticFrobeniusProbe (Kstar 3) Ω Nat.prime_two hp (by omega)
    let : w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := hw
    obtain ⟨ρ, hρ, ht⟩ :=
      eisensteinStrictProbeAboveFive Ω hFive c hc ι 2 (by simp) w A σ hl hA hσ hnonzero
    exact hTwo (eisensteinObstructionAtTwo hne EisensteinUnitaryCRT2.exactUnitaryDeterminantGrouped _
      (spectra.atTwo w A σ hl hA hσ ρ hρ) ht)
  · obtain ⟨w, A, σ, hw, hl, hA, hσ⟩ :=
      existsArithmeticFrobeniusProbe (Kstar 3) Ω (by decide : Nat.Prime 5) hp (by omega)
    let : w.asIdeal.LiesOver (Ideal.span {(5 : ℤ)}) := hw
    obtain ⟨ρ, hρ, ht⟩ :=
      eisensteinStrictProbeAboveFive Ω hFive c hc ι 5 (by simp) w A σ hl hA hσ hnonzero
    exact hProbe5 (eisensteinObstructionAtFive hne EisensteinUnitaryCRT5.exactUnitaryDeterminantGrouped _
      (spectra.atFive w A σ hl hA hσ ρ hρ) ht)

theorem cyclotomicWeightComponentEqZeroAtUnobstructedPrime62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hFive : 5 < ℓ)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ) (spectra : ProbeSpectra62 Ω ι)
    (hOb : ¬ ℓ ∣ obstruction2 ∨ ¬ ℓ ∣ obstruction5)
    (C : IntermediateField ℚ Ω) [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (v : cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω ℓ C)) : v = 0 := by
  apply Subtype.ext
  show v.val = 0
  by_contra hv
  exact notVanishOfClassEigenvectorAboveFive ℓ Ω C hFive c hc
    (cyclotomicClassGroupAction Ω ℓ C) (cyclotomicClassGroupAction_on_prime_class Ω ℓ C)
    v.val hv v.property (strictSelmerVanishing62AtUnobstructedPrime Ω hFive c hc ι spectra hOb)

#print axioms strictSelmerVanishing62AtUnobstructedPrime
#print axioms cyclotomicWeightComponentEqZeroAtUnobstructedPrime62

end K124
