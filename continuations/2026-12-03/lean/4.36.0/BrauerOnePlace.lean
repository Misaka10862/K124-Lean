import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.HasseNoether
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

namespace K124
open ClassFieldTheory.Brauer NumberField IsDedekindDomain
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

/-- Global reciprocity and the local invariant embeddings exclude a Brauer class
with a single potentially nonzero local invariant. -/
theorem brauer_eq_zero_of_invariants_away (w₀ : Place K) (x : Br K)
    (hoff : ∀ w : Place K, w ≠ w₀ → placeBrauerInvariant K w (localization K x w) = 0) : x = 0 := by
  classical
  let z := localization K x
  have oneCoord : z = DirectSum.of (fun w : Place K => Br (placeCompletion K w)) w₀ (z w₀) := by
    ext w
    by_cases h : w = w₀
    · subst w
      exact (DirectSum.of_eq_same (β := fun u : Place K => Br (placeCompletion K u)) w₀ (z w₀)).symm
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      exact (placeBrauerInvariant_injective K w) ((hoff w h).trans (map_zero _).symm)
  have hs : sumLocalInv K z = 0 := sumLocalInv_localization_eq_zero K x
  rw [oneCoord, sumLocalInv_single] at hs
  have h₀ : z w₀ = 0 := (placeBrauerInvariant_injective K w₀) (hs.trans (map_zero _).symm)
  apply (brauerHasseNoether K).1
  change z = localization K 0
  rw [oneCoord, h₀, map_zero, map_zero]

/-- For an odd prime cyclotomic field there is just one finite place above
the conductor, and every infinite place is complex. Vanishing of the actual
local invariants away from that conductor already forces the global class to zero. -/
theorem cyclotomicBrauer_eq_zero_of_invariants_off_conductor (p : ℕ) [Fact p.Prime]
    (hp : 2 < p) [IsCyclotomicExtension {p} ℚ K] (x : Br K)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∉ v.asIdeal →
      placeBrauerInvariant K (.inl v) (localization K x (.inl v)) = 0) : x = 0 := by
  classical
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, by simp, hp⟩
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have card : (P.primesOver (𝓞 K)).ncard = 1 := IsCyclotomicExtension.Rat.ncard_primesOver_of_prime p K
  obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp card
  have hm : Q ∈ P.primesOver (𝓞 K) := by rw [hQ]; exact Set.mem_singleton Q
  have hP : P ≠ ⊥ := by simpa [P] using (Fact.out : p.Prime).ne_zero
  let w₀ : HeightOneSpectrum (𝓞 K) := ⟨Q, hm.1, Ideal.ne_bot_of_mem_primesOver hP hm⟩
  apply brauer_eq_zero_of_invariants_away K (.inl w₀) x
  intro w hw
  cases w with
  | inl v =>
    apply hoff
    intro hv
    let : v.asIdeal.IsPrime := v.isPrime
    have hL : v.asIdeal.LiesOver P := by
      rw [Ideal.liesOver_iff]
      apply (Int.ideal_span_isMaximal_of_prime p).eq_of_le Ideal.IsPrime.ne_top'
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      exact hv
    have hmem : v.asIdeal ∈ P.primesOver (𝓞 K) := ⟨v.isPrime,hL⟩
    rw [hQ,Set.mem_singleton_iff] at hmem
    exact hw (congrArg Sum.inl (HeightOneSpectrum.ext hmem))
  | inr v =>
    have hz : localization K x (.inr v) = 0 :=
      (complexPlace_br_subsingleton (IsTotallyComplex.isComplex v)).elim _ _
    rw [hz, map_zero]

#print axioms brauer_eq_zero_of_invariants_away
#print axioms cyclotomicBrauer_eq_zero_of_invariants_off_conductor
end
end K124
