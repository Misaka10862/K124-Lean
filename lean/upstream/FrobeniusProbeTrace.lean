import SelmerAtProbe
import ProbeIdealNorm
import ReciprocityTheory.GaloisValuations.Global
import Mathlib.Tactic.Ring

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base

/-- The target trace of the actual pointwise estimate at a residue-degree-two
probe, using an arithmetic Frobenius. -/
theorem targetTraceAtInertProbe
    (Ω K : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (c : Coef ℓ) (e q : ℕ)
    (w : HeightOneSpectrum (𝓞 K)) (A : ValuationSubring Ω) (σ : G K Ω)
    (hl : (ℓ : 𝓞 K) ∉ w.asIdeal) (hA : IsPlaceOver A w)
    (hσ : IsFrob A (normV w) σ) (hnorm : normV w = q ^ 2) :
    targetTrace Ω K c e (1 : DirichletCharacter c.O 2) σ =
      1 + (q : Qbar ℓ) ^ (2 * e) + ((q : Qbar ℓ) ^ (2 * e))⁻¹ := by
  let g := galEmb ℚ K Ω σ
  let u := chiO ℚ Ω ℓ c.O g
  let f := algebraMap c.O (PadicAlgCl ℓ)
  have hcyc : (cycZ ℚ Ω ℓ g).val = (q ^ 2 : ℕ) := by
    change (cycZ K Ω ℓ σ).val = _
    rw [cycZ_of_isFrob hl hA hσ, hnorm]
  have hu : f u.val = (q : Qbar ℓ) ^ 2 := by
    change algebraMap c.O (PadicAlgCl ℓ)
      (algebraMap ℤ_[ℓ] c.O (cycZ ℚ Ω ℓ g).val) = _
    rw [← IsScalarTower.algebraMap_apply ℤ_[ℓ] c.O (PadicAlgCl ℓ), hcyc, map_natCast,
      Nat.cast_pow]
  have hpow : f ((u ^ e).val) = (q : Qbar ℓ) ^ (2 * e) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hu, pow_mul]
  have hinv : f (((u ^ e)⁻¹ : c.Oˣ).val) = ((q : Qbar ℓ) ^ (2 * e))⁻¹ := by
    rw [← hpow]
    change ((Units.map f.toMonoidHom ((u ^ e)⁻¹) : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) =
      ((Units.map f.toMonoidHom (u ^ e) : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val]
  have htrivial : Chr.dirG ℚ Ω (1 : DirichletCharacter c.O 2) = 1 := by
    ext τ
    simp [Chr.dirG]
  simp only [targetTrace, Chr.Psi, MonoidHom.mul_apply, MonoidHom.zpow_apply, htrivial,
    MonoidHom.one_apply, mul_one, zpow_natCast]
  change f ((u ^ e).val + 1 + ((u ^ e)⁻¹ : c.Oˣ).val) = _
  rw [map_add, map_add, map_one, hpow, hinv, add_comm _ (1 : Qbar ℓ)]

private theorem valuationPowSubLtOne {Ω : Type} [Field Ω] (A : ValuationSubring Ω)
    {a b : Ω} (ha : A.valuation a ≤ 1) (hb : A.valuation b ≤ 1)
    (hab : A.valuation (a - b) < 1) (n : ℕ) : A.valuation (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero =>
    simp only [pow_zero, sub_self, map_zero]
    exact (zero_le : 0 ≤ A.valuation (a - b)).trans_lt hab
  | succ n ih =>
    rw [pow_succ a, pow_succ b,
      show a ^ n * a - b ^ n * b = a ^ n * (a - b) + (a ^ n - b ^ n) * b by ring]
    apply A.valuation.map_add_lt
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le ha)).trans_lt hab
    · rw [map_mul]
      exact (mul_le_of_le_one_right' hb).trans_lt ih

/-- Squaring a Frobenius over a rational probe gives the Frobenius exponent of
the residue-degree-two place. -/
theorem isFrobSquare {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    {A : ValuationSubring Ω} {q : ℕ} {τ : G K Ω} (hτ : IsFrob A q τ) :
    IsFrob A (q ^ 2) (τ ^ 2) := by
  have ht : τ ∈ Dec (F := K) A := mem_Dec.mpr hτ.1
  refine ⟨mem_Dec.mp (Subgroup.pow_mem _ ht 2), fun x hx => ?_⟩
  have hτx : A.valuation (τ x) ≤ 1 := by
    rw [A.valuation_le_one_iff, apply_mem_iff_of_mem_Dec ht, ← A.valuation_le_one_iff]
    exact hx
  have hxq : A.valuation (x ^ q) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ zero_le hx
  have hd := valuationPowSubLtOne A hτx hxq (hτ.2 x hx) q
  rw [pow_two, AlgEquiv.mul_apply, pow_two q, pow_mul]
  rw [show τ (τ x) - (x ^ q) ^ q = (τ (τ x) - (τ x) ^ q) +
    ((τ x) ^ q - (x ^ q) ^ q) by ring]
  exact A.valuation.map_add_lt (hτ.2 (τ x) hτx) hd

/-- An unramified representation sends an inert Frobenius to the square of
the rational Frobenius in the comparison of the two traces. -/
theorem unramifiedImageOfFrobSquare {K Ω R : Type}
    [Field K] [NumberField K] [Field Ω] [Algebra ℚ Ω] [Algebra K Ω]
    [IsScalarTower ℚ K Ω] [Group R]
    {A : ValuationSubring Ω} {q : ℕ} {τ : G ℚ Ω} {σ : G K Ω}
    (hτ : IsFrob A q τ) (hσ : IsFrob A (q ^ 2) σ)
    (W : G ℚ Ω →* R) (hUnram : ∀ s ∈ Ine (F := ℚ) A, W s = 1) :
    W (σ.restrictScalars ℚ) = W τ ^ 2 := by
  have hσ' : IsFrob A (q ^ 2) (σ.restrictScalars ℚ) := ⟨hσ.1, hσ.2⟩
  have hI := inv_mul_mem_Ine_of_isFrob hσ' (isFrobSquare hτ)
  have h := hUnram _ hI
  rw [map_mul, map_inv, map_pow] at h
  calc
    W (σ.restrictScalars ℚ) = W (σ.restrictScalars ℚ) * 1 := by rw [mul_one]
    _ = W (σ.restrictScalars ℚ) * ((W (σ.restrictScalars ℚ))⁻¹ * W τ ^ 2) := by rw [h]
    _ = W τ ^ 2 := by rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- The pointwise Gaussian target at q = 3, with the verified residue cardinality. -/
theorem gaussianTargetTrace62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (c : Coef ℓ)
    (w : HeightOneSpectrum (𝓞 GaussianField))
    [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
    (A : ValuationSubring Ω) (σ : G GaussianField Ω)
    (hl : (ℓ : 𝓞 GaussianField) ∉ w.asIdeal) (hA : IsPlaceOver A w)
    (hσ : IsFrob A (normV w) σ) :
    targetTrace Ω GaussianField c 62 (1 : DirichletCharacter c.O 2) σ =
      1 + (3 : Qbar ℓ) ^ 124 + ((3 : Qbar ℓ) ^ 124)⁻¹ :=
  targetTraceAtInertProbe Ω GaussianField c 62 3 w A σ hl hA hσ (gaussianProbeIdealNorm w)

/-- The pointwise targets at q = 2 and q = 5 in the third cyclotomic field. -/
theorem eisensteinTargetTrace62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra EisensteinCyclotomicField Ω] [IsAlgClosure EisensteinCyclotomicField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (c : Coef ℓ) (q : ℕ) (hq : q ∈ ({2, 5} : Set ℕ))
    (w : HeightOneSpectrum (𝓞 EisensteinCyclotomicField))
    [w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (A : ValuationSubring Ω) (σ : G EisensteinCyclotomicField Ω)
    (hl : (ℓ : 𝓞 EisensteinCyclotomicField) ∉ w.asIdeal) (hA : IsPlaceOver A w)
    (hσ : IsFrob A (normV w) σ) :
    targetTrace Ω EisensteinCyclotomicField c 62 (1 : DirichletCharacter c.O 2) σ =
      1 + (q : Qbar ℓ) ^ 124 + ((q : Qbar ℓ) ^ 124)⁻¹ :=
  targetTraceAtInertProbe Ω EisensteinCyclotomicField c 62 q w A σ hl hA hσ
    (eisensteinProbeIdealNorm q hq w)

#print axioms targetTraceAtInertProbe
#print axioms isFrobSquare
#print axioms unramifiedImageOfFrobSquare
#print axioms gaussianTargetTrace62
#print axioms eisensteinTargetTrace62

end K124
