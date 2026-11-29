import AdmissibleClassicalTrace
import FrobeniusProbeTrace
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.LevelKO

set_option maxHeartbeats 4000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V
  UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.U3 UpperTheory.V.Z.Win

private theorem notMemOfCoprime {q N : ℕ} {w : HeightOneSpectrum (𝓞 ℚ)}
    (hq : (q : 𝓞 ℚ) ∈ w.asIdeal) (h : q.Coprime N) :
    (N : 𝓞 ℚ) ∉ w.asIdeal := by
  intro hN
  have hcop : IsCoprime (q : 𝓞 ℚ) (N : 𝓞 ℚ) := h.cast
  obtain ⟨a, b, hab⟩ := hcop
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (hab ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left a hq) (w.asIdeal.mul_mem_left b hN)))

private theorem fixesMuSixOfFixesMuThree {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (s : G ℚ Ω) (h : ∀ x : Ω, x ^ 3 = 1 → s x = x) :
    ∀ z : Ω, z ^ 6 = 1 → s z = z := by
  intro z hz
  have hn : z ≠ 0 := by
    intro h0
    simp [h0] at hz
  have h2 : s (z ^ 2) = z ^ 2 := h (z ^ 2) (by simpa only [← pow_mul] using hz)
  have hpow : (z ^ 3) ^ 2 = (1 : Ω) ^ 2 := by
    simpa only [← pow_mul, one_pow] using hz
  have h3 : s (z ^ 3) = z ^ 3 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpow with he | he <;> simp [he]
  have hquot : z ^ 3 / z ^ 2 = z := by
    apply (div_eq_iff (pow_ne_zero 2 hn)).2
    rw [pow_succ z 2, mul_comm]
  calc
    s z = s (z ^ 3 / z ^ 2) := by rw [hquot]
    _ = z ^ 3 / z ^ 2 := by rw [map_div₀, h3, h2]
    _ = z := hquot

private theorem inertiaFixesProbeLevel
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {q M : ℕ} (hprobe : (M = 6 ∧ (q = 2 ∨ q = 5)) ∨ (M = 8 ∧ q = 3))
    (w : HeightOneSpectrum (𝓞 ℚ)) (hqw : (q : 𝓞 ℚ) ∈ w.asIdeal)
    (A : ValuationSubring Ω) (hA : IsPlaceOver A w) (s : G ℚ Ω) (hs : s ∈ Ine (F := ℚ) A) :
    ∀ z : Ω, z ^ M = 1 → s z = z := by
  rcases hprobe with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · apply fixesMuSixOfFixesMuThree s
    exact UpperTheory.inertia_fixes_roots_of_unity_prime_to_residue_char ℚ Ω w A hA 3
      (notMemOfCoprime hqw (by decide)) s hs
  · exact UpperTheory.inertia_fixes_roots_of_unity_prime_to_residue_char ℚ Ω w A hA 6
      (notMemOfCoprime hqw (by decide)) s hs
  · exact UpperTheory.inertia_fixes_roots_of_unity_prime_to_residue_char ℚ Ω w A hA 8
      (notMemOfCoprime hqw (by decide)) s hs

/-- The level condition in the Type II predicate gives unramifiedness at
all three rational probes, including the probe 2 at level 6. -/
theorem typeIIUnramifiedAtInertProbe
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ q M : ℕ} [Fact ℓ.Prime] (hlarge : 2 ^ 31 < ℓ)
    (hprobe : (M = 6 ∧ (q = 2 ∨ q = 5)) ∨ (M = 8 ∧ q = 3))
    (w : HeightOneSpectrum (𝓞 ℚ)) (hqw : (q : 𝓞 ℚ) ∈ w.asIdeal)
    (B : ValuationSubring Ω) (hB : B.valuation (q : Ω) < 1)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hlevel : LevelAway ℓ M W) :
    ∀ s ∈ Ine (F := ℚ) B, W s = 1 := by
  have hq : q.Prime := by
    rcases hprobe with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hq_le : q ≤ 5 := by
    rcases hprobe with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> decide
  have h5 : 5 < ℓ := by norm_num at hlarge; omega
  have hl : (ℓ : 𝓞 ℚ) ∉ w.asIdeal :=
    notMemOfCoprime hqw ((Nat.coprime_primes hq (Fact.out : ℓ.Prime)).2
      (ne_of_lt (hq_le.trans_lt h5)))
  obtain ⟨A, hA, χ, hχ, g, hg⟩ := hlevel w hl
  have hAq : A.valuation (q : Ω) < 1 := by
    simpa using (hA (q : 𝓞 ℚ)).2 hqw
  have hw : ∀ s ∈ Ine (F := ℚ) A, W s = 1 := by
    intro s hs
    have hchar (i : Fin 2) : χ i s = 1 :=
      hχ i s (inertiaFixesProbeLevel Ω hprobe w hqw A hA s hs)
    have hgw : g * W s * g⁻¹ = 1 := by
      apply Units.ext
      rw [hg s hs]
      simp [hchar]
    calc
      W s = g⁻¹ * (g * W s * g⁻¹) * g := by group
      _ = 1 := by rw [hgw, mul_one, inv_mul_cancel]
  obtain ⟨u, _, hu⟩ := (Chr.placesQ Ω).2.2 q B A hq hB hAq
  intro s hs
  have hs' := hw (u⁻¹ * s * u) (hu s hs)
  rw [map_mul, map_mul, map_inv] at hs'
  calc
    W s = W u * ((W u)⁻¹ * W s * W u) * (W u)⁻¹ := by group
    _ = 1 := by rw [hs', mul_one, mul_inv_cancel]

/-- A Type II witness has the squared rational Frobenius trace at each
inert probe, by its own level condition. -/
theorem admissibleTypeIITraceAtInertProbe
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [IsAlgClosure ℚ Ω] [Algebra K Ω] [IsScalarTower ℚ K Ω]
    {ℓ q M : ℕ} [Fact ℓ.Prime] (hlarge : 2 ^ 31 < ℓ)
    (hprobe : (M = 6 ∧ (q = 2 ∨ q = 5)) ∨ (M = 8 ∧ q = 3))
    (w : HeightOneSpectrum (𝓞 ℚ)) (hqw : (q : 𝓞 ℚ) ∈ w.asIdeal)
    (B : ValuationSubring Ω) (hB : B.valuation (q : Ω) < 1)
    (ι : Qbar ℓ ≃+* ℂ) (e : ℕ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (h : UpperTheory.V.Z.Win.Dn.Adm2A ι e M ρ)
    (σ : G K Ω) (τ : G ℚ Ω) (hσ : IsFrob B (q ^ 2) σ) (hτ : IsFrob B q τ) :
    ∃ W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ),
      (∃ f : Newform (2 * e + 1), f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(e : ℤ))))) ∧
      Level ℓ M ![(e : ℤ), -(e : ℤ)] W ∧
      IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W) ∧
      (ρ σ).val.trace = 1 + (W τ).val.trace ^ 2 - 2 * (W τ).val.det := by
  obtain ⟨W, hf, hlevel, hdet, htrace⟩ := admissibleTypeIITraceSquare ι e M ρ h
  have hU := typeIIUnramifiedAtInertProbe Ω hlarge hprobe w hqw B hB W hlevel.away
  exact ⟨W, hf, hlevel, hdet, htrace σ τ (unramifiedImageOfFrobSquare hτ hσ W hU)⟩

#print axioms typeIIUnramifiedAtInertProbe
#print axioms admissibleTypeIITraceAtInertProbe

end K124
