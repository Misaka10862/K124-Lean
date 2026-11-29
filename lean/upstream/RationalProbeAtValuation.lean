import Development.AutomorphicArithmetic.AutomorphicVarieties.CharacterLevelBounds.PlacesQ

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal

open private vQ isPlaceOver_vQ from Development.AutomorphicArithmetic.AutomorphicVarieties.CharacterLevelBounds.PlacesQ

/-- Use the same valuation for the inert and rational Frobenius elements.
The rational place lies below that valuation and has residue cardinality q. -/
theorem rationalFrobeniusAtValuation
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {q ℓ : ℕ} [Fact q.Prime] [Fact ℓ.Prime] (hne : q ≠ ℓ)
    (A : ValuationSubring Ω) (hA : A.valuation (q : Ω) < 1) :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (τ : G ℚ Ω),
      normV v = q ∧ (ℓ : 𝓞 ℚ) ∉ v.asIdeal ∧ IsPlaceOver A v ∧ IsFrob A q τ := by
  let v := vQ q
  have hSpan : Ideal.span {((q : ℕ) : ℤ)} =
      Ideal.map Rat.ringOfIntegersEquiv.toRingHom v.asIdeal := by
    change _ = Ideal.map _ (Ideal.span {((q : ℕ) : 𝓞 ℚ)})
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hNorm : normV v = q := by
    unfold normV
    rw [Nat.card_congr (Ideal.quotientEquiv v.asIdeal _
      Rat.ringOfIntegersEquiv hSpan).toEquiv]
    exact Int.card_ideal_quot q
  have hL : (ℓ : 𝓞 ℚ) ∉ v.asIdeal := by
    change (ℓ : 𝓞 ℚ) ∉ Ideal.span {((q : ℕ) : 𝓞 ℚ)}
    rw [Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast, map_natCast]
    intro h
    have hd : q ∣ ℓ := by exact_mod_cast h
    exact (Nat.dvd_prime (Fact.out : ℓ.Prime)).mp hd |>.elim (Fact.out : q.Prime).ne_one hne
  have hV : IsPlaceOver A v := isPlaceOver_vQ A hA
  obtain ⟨τ, hτ⟩ := exists_isFrob hV
  exact ⟨v, τ, hNorm, hL, hV, hNorm ▸ hτ⟩

/-- The valuation below an actual probe sees the rational prime in its
maximal ideal. This matches the arithmetic Frobenius choices. -/
theorem valuationLtOneAtProbe {K Ω : Type} [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] {q : ℕ}
    (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (A : ValuationSubring Ω) (hA : IsPlaceOver A w) :
    A.valuation (q : Ω) < 1 := by
  have hComap : Ideal.span {(q : ℤ)} = w.asIdeal.comap (algebraMap ℤ (𝓞 K)) :=
    (Ideal.liesOver_iff _ _).mp inferInstance
  have hmem : (q : ℤ) ∈ w.asIdeal.comap (algebraMap ℤ (𝓞 K)) :=
    hComap ▸ Ideal.subset_span (by simp)
  have hQ : (q : 𝓞 K) ∈ w.asIdeal := by
    simpa only [Ideal.mem_comap, map_natCast] using hmem
  simpa using (hA (q : 𝓞 K)).2 hQ

#print axioms rationalFrobeniusAtValuation
#print axioms valuationLtOneAtProbe

end K124
