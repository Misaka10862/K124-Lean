import ProbeIdealNorm
import Mathlib.RingTheory.Ideal.GoingUp

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal

/-- Choose a place and an arithmetic Frobenius for a rational probe different
from the coefficient prime. The place may lie above an inert prime. -/
theorem existsArithmeticFrobeniusProbe
    (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {q ℓ : ℕ} (hq : q.Prime) (hℓ : ℓ.Prime) (hne : q ≠ ℓ) :
    ∃ (w : HeightOneSpectrum (𝓞 K)) (A : ValuationSubring Ω) (σ : G K Ω),
      w.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) ∧
      (ℓ : 𝓞 K) ∉ w.asIdeal ∧ IsPlaceOver A w ∧ IsFrob A (normV w) σ := by
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  let : Fact q.Prime := ⟨hq⟩
  let : p.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  obtain ⟨P, hMax, hP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p
  have hComap : p = P.comap (algebraMap ℤ (𝓞 K)) := (Ideal.liesOver_iff _ _).mp hP
  have hqMem : (q : 𝓞 K) ∈ P := by
    have h : (q : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 K)) := by
      rw [← hComap]
      exact Ideal.subset_span (by simp)
    simpa only [Ideal.mem_comap, map_natCast] using h
  have hPne : P ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hqMem
    exact (Nat.cast_ne_zero.mpr hq.ne_zero) hqMem
  let w : HeightOneSpectrum (𝓞 K) := ⟨P, hMax.isPrime, hPne⟩
  have hAway : (ℓ : 𝓞 K) ∉ w.asIdeal := by
    intro hℓMem
    have h : (ℓ : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 K)) := by
      simpa only [Ideal.mem_comap, map_natCast] using hℓMem
    rw [← hComap] at h
    have hdvd : q ∣ ℓ := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp h)
    exact (Nat.dvd_prime hℓ).mp hdvd |>.elim hq.ne_one hne
  exact ⟨w, placeOf Ω w, frobOf Ω w, hP, hAway, isPlaceOver_placeOf Ω w, isFrob_frobOf Ω w⟩

#print axioms existsArithmeticFrobeniusProbe

end K124
