import ThreeProbeSelmer

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124

open NumberField Formalism.ConjugateSelfDual GlobalTheory.GalOfCusp
  UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.Z.J UpperTheory.V.SmallClassNumbers

/-- If the comparison at small primes eliminates them, and a large prime
dividing the order gives a strict Selmer class, the three verified probes
force the order to be one. The comparison with the algebraic K-group is
an input, expressed in terms of its finite order. -/
theorem orderOneOfThreeProbeComparison62
    {order : ℕ}
    (pointwise : OneCharU_s)
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    (hDet2 : EisensteinUnitaryCRT2.shifted.det = EisensteinUnitaryCRT2.expected)
    (hDet5 : EisensteinUnitaryCRT5.shifted.det = EisensteinUnitaryCRT5.expected)
    (spectra : ∀ (ℓ : ℕ) [Fact ℓ.Prime], 2 ^ 31 < ℓ →
      ∃ ι : Qbar ℓ ≃+* ℂ, ProbeSpectra62 Ω ι)
    (noSmallPrime : ∀ ℓ, ℓ.Prime → ℓ ≤ 2 ^ 31 → ¬ ℓ ∣ order)
    (compare : ∀ (ℓ : ℕ) [Fact ℓ.Prime], 2 ^ 31 < ℓ → ℓ ∣ order →
      ∃ c : Coef ℓ, c.O = ⊥ ∧ ¬ Vanish Ω ℓ c 62) :
    order = 1 := by
  by_contra h
  obtain ⟨ℓ, hp, hd⟩ := Nat.exists_prime_and_dvd h
  have hLarge : 2 ^ 31 < ℓ := lt_of_not_ge fun hℓ => noSmallPrime ℓ hp hℓ hd
  let : Fact ℓ.Prime := ⟨hp⟩
  obtain ⟨ι, hSpectra⟩ := spectra ℓ hLarge
  obtain ⟨c, hc, hnonzero⟩ := compare ℓ hLarge hd
  exact hnonzero (strictSelmerVanishing62OfProbeSpectra pointwise Ω hLarge c hc ι hDet2 hDet5 hSpectra)

#print axioms orderOneOfThreeProbeComparison62

end K124
