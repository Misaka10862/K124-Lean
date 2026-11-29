import StrictSelmerAtProbe
import FrobeniusProbeTrace
import Development.AutomorphicArithmetic.AutomorphicVarieties.SmallClassNumbers.ClassNumberThree

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
  UpperTheory.V.Z.J UpperTheory.V.SmallClassNumbers Polynomial
open scoped Cyclotomic

noncomputable section

/-- The splitting-field model used in the upstream strict Selmer estimate
is the third cyclotomic field. -/
def eisensteinKstarEquiv : Kstar 3 ≃ₐ[ℚ] EisensteinCyclotomicField := by
  let F := EisensteinCyclotomicField
  let ζ : F := IsCyclotomicExtension.zeta 3 ℚ F
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ F
  have hne : ζ - 1 ≠ 0 := by
    intro h
    have h1 : ζ ^ 1 = 1 := by simpa only [pow_one] using sub_eq_zero.mp h
    exact (by decide : ¬ (3 : ℕ) ∣ 1) (hζ.dvd_of_pow_eq_one 1 h1)
  have hz : ζ ^ 2 + ζ + 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hne
    calc
      (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hζ.pow_eq_one
  let s : F := 2 * ζ + 1
  have hs : s ^ 2 = -(3 : F) := by
    dsimp [s]
    linear_combination 4 * hz
  let f : ℚ[X] := X ^ 2 + C ((3 : ℕ) : ℚ)
  have hsplit : Splits (f.map (algebraMap ℚ F)) := by
    have heq : f.map (algebraMap ℚ F) = (X + C s) * (X + C (-s)) := by
      change (X ^ 2 + C ((3 : ℕ) : ℚ)).map (algebraMap ℚ F) = _
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_natCast]
      have hThree : ((3 : ℕ) : F) = -(s ^ 2) := by
        linear_combination hs
      rw [hThree]
      simp only [map_neg, map_pow]
      ring
    rw [heq]
    exact (Splits.X_add_C _).mul (Splits.X_add_C _)
  letI : IsSplittingField ℚ (Kstar 3) f := by
    have h := Polynomial.IsSplittingField.splittingField (K := ℚ) f
    have h' : IsSplittingField ℚ f.SplittingField f := by
      convert h
      exact Subsingleton.elim _ _
    exact h'
  let φ : Kstar 3 →ₐ[ℚ] F := IsSplittingField.lift (Kstar 3) f hsplit
  have hsD := (kstar 3 Nat.prime_three (by decide)).2.2.1
  have hsF : Module.finrank ℚ F = 2 :=
    (IsCyclotomicExtension.Rat.finrank 3 F).trans (by decide)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := φ.toLinearMap) (hsD.trans hsF.symm)).mp φ.injective
  exact AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩

instance eisensteinKstarCyclotomic : IsCyclotomicExtension {3} ℚ (Kstar 3) :=
  IsCyclotomicExtension.equiv {3} ℚ EisensteinCyclotomicField eisensteinKstarEquiv.symm

instance eisensteinKstarCM : IsCMField (Kstar 3) :=
  IsCyclotomicExtension.Rat.isCMField (Kstar 3) (S := {3}) ⟨3, by simp, by decide⟩

/-- The residue field at either Eisenstein probe has cardinality q squared in
the same field model used in the strict Selmer theory. -/
theorem eisensteinKstarProbeNorm (q : ℕ) (hq : q ∈ ({2, 5} : Set ℕ))
    (w : HeightOneSpectrum (𝓞 (Kstar 3))) [w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] :
    normV w = q ^ 2 := by
  let : IsGalois ℚ (Kstar 3) := IsCyclotomicExtension.isGalois {3} ℚ (Kstar 3)
  have hq' : q = 2 ∨ q = 5 := by simpa using hq
  have : Fact q.Prime := ⟨by rcases hq' with rfl | rfl <;> decide⟩
  have hnd : ¬ q ∣ 3 := by rcases hq' with rfl | rfl <;> decide
  have hdeg : w.asIdeal.inertiaDeg ℤ = 2 := by
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(q : ℤ)}) w.asIdeal Gal(Kstar 3/ℚ),
      IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd q (Kstar 3) hnd]
    refine (orderOf_eq_iff (by decide : 0 < 2)).2 ⟨?_, ?_⟩
    · rcases hq' with rfl | rfl <;> decide
    · intro n hn hpos
      have hOne : n = 1 := by omega
      subst n
      rcases hq' with rfl | rfl <;> decide
  have hnorm := (Ideal.pow_inertiaDeg q w.asIdeal).symm
  rwa [hdeg, Ideal.absNorm_apply, Submodule.cardQuot_apply] at hnorm

/-- A nonzero strict Selmer class produces an admissible near-trace witness
at each of the two Eisenstein probes. -/
theorem eisensteinStrictProbe62
    (pointwise : OneCharU_s)
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hlarge : 2 ^ 31 < ℓ)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ)
    (q : ℕ) (hq : q ∈ ({2, 5} : Set ℕ))
    (w : HeightOneSpectrum (𝓞 (Kstar 3))) [w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (A : ValuationSubring Ω) (σ : G (Kstar 3) Ω)
    (hl : (ℓ : 𝓞 (Kstar 3)) ∉ w.asIdeal) (hA : IsPlaceOver A w)
    (hσ : IsFrob A (normV w) σ) (hnonzero : ¬ Vanish Ω ℓ c 62) :
    ∃ ρ : G (Kstar 3) Ω →* GL (Fin 3) (Qbar ℓ),
      (Adm3U_s ι 62 2 ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι 62 6 ρ) ∧
      ‖(ρ σ).val.trace - (1 + (q : Qbar ℓ) ^ 124 + ((q : Qbar ℓ) ^ 124)⁻¹)‖ < 1 := by
  have h5 : 5 ≤ ℓ := by norm_num at hlarge; omega
  have hWeight : ¬ ℓ - 1 ∣ 2 * 62 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2 * 62) hd
    norm_num at hlarge hle
    omega
  obtain ⟨ρ, hadm, ht⟩ := smallTraceWitnessOfStrictSelmerClass pointwise Ω (Kstar 3) c hc 62
    (gd Ω ℓ 62 (by decide) (by decide) h5 hWeight) ι σ hnonzero
  refine ⟨ρ, ?_, ?_⟩
  · have hM : 2 * (discr (Kstar 3)).natAbs = 6 := calc
      _ = 2 * (-((3 : ℕ) : ℤ)).natAbs := by rw [(kstar 3 Nat.prime_three (by decide)).1]
      _ = _ := by decide
    simpa only [hM] using hadm
  · rw [targetTraceAtInertProbe Ω (Kstar 3) c 62 q w A σ hl hA hσ
      (eisensteinKstarProbeNorm q hq w)] at ht
    exact ht

#print axioms eisensteinKstarEquiv
#print axioms eisensteinKstarProbeNorm
#print axioms eisensteinStrictProbe62

end

end K124
