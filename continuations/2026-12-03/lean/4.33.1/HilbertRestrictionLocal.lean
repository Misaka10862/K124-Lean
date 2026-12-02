import Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.SelmerTransport.Places
import CyclotomicPrincipalPrime
import RationalCyclotomicResidue

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  UpperTheory.V.Base GroundTheory.Global
open scoped Pointwise nonZeroDivisors

noncomputable section

section

variable (K Ω : Type) [Field K] [NumberField K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
  [IsAlgClosure K Ω]

local notation "H" => hilbertClassField K Ω

private theorem hilbertPlacesAt (ℓ : ℕ) [Fact ℓ.Prime]
    (A : ValuationSubring Ω) (hA : A ≠ ⊤) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 H)),
      IsPlaceOver A v ∧ IsPlaceOver A w ∧ w.asIdeal.LiesOver v.asIdeal := by
  have : IsAlgClosure H Ω :=
    ⟨inferInstance, Algebra.IsAlgebraic.extendScalars (algebraMap K H).injective⟩
  obtain ⟨v, hv⟩ := (places K Ω ℓ A).1 hA
  obtain ⟨w, hw⟩ := (places H Ω ℓ A).1 hA
  refine ⟨v, w, hv, hw, ⟨?_⟩⟩
  ext x
  rw [Ideal.under, Ideal.mem_comap, ← hv, ← hw]
  rfl

omit [IsAlgClosure K Ω] in
private theorem hilbertRestrictionStabilizes {A : ValuationSubring Ω}
    {w : HeightOneSpectrum (𝓞 H)} (hw : IsPlaceOver A w) {σ : G K Ω}
    (hσ : σ ∈ Dec (F := K) A) :
    σ.restrictNormal H ∈ MulAction.stabilizer (H ≃ₐ[K] H) w.asIdeal := by
  rw [MulAction.mem_stabilizer_iff]
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hw, ← hw]
  change A.valuation (algebraMap H Ω (((σ.restrictNormal H)⁻¹ : H ≃ₐ[K] H) (x : H))) < 1 ↔ _
  have hInv : (σ⁻¹ : G K Ω).restrictNormal H = (σ.restrictNormal H)⁻¹ :=
    map_inv (AlgEquiv.restrictNormalHom H) σ
  rw [← hInv, AlgEquiv.restrictNormal_commutes]
  exact valuation_apply_lt_one_iff ((Dec (F := K) A).inv_mem hσ) _

omit [IsAlgClosure K Ω] in
private theorem hilbertRestrictionInertia {A : ValuationSubring Ω}
    {w : HeightOneSpectrum (𝓞 H)} (hw : IsPlaceOver A w) {σ : G K Ω}
    (hσ : σ ∈ Ine (F := K) A) :
    σ.restrictNormal H ∈ w.asIdeal.inertia (H ≃ₐ[K] H) := by
  intro x
  change σ.restrictNormal H • x - x ∈ w.asIdeal
  rw [← hw]
  change A.valuation (algebraMap H Ω (((σ.restrictNormal H) (x : H)) - (x : H))) < 1
  rw [map_sub, AlgEquiv.restrictNormal_commutes]
  exact hσ.2 _ ((A.valuation_le_one_iff _).2 (mem_of_isIntegral_int A x.isIntegral_coe.algebraMap))

/-- Every absolute inertia element acts trivially on the Hilbert class field. -/
theorem hilbertRestriction_eq_one_of_inertia (ℓ : ℕ) [Fact ℓ.Prime]
    (A : ValuationSubring Ω) (σ : G K Ω) (hσ : σ ∈ Ine (F := K) A) :
    σ.restrictNormal H = 1 := by
  by_cases hA : A = ⊤
  · rw [(places K Ω ℓ A).2.1 hA |>.1, Subgroup.mem_bot] at hσ
    rw [hσ]
    exact map_one (AlgEquiv.restrictNormalHom H)
  obtain ⟨v, w, _, hw, hWV⟩ := hilbertPlacesAt K Ω ℓ A hA
  have : w.asIdeal.LiesOver v.asIdeal := hWV
  have : IsGaloisGroup (H ≃ₐ[K] H) (𝓞 K) (𝓞 H) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K H
  have hRam : w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    (isUnramifiedIn_iff_ramificationIdx K H v).mp
      ((isUnramifiedEverywhere_hilbertClassField K Ω).1 v) w hWV
  have hCard : Nat.card (w.asIdeal.inertia (H ≃ₐ[K] H)) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal (H ≃ₐ[K] H), hRam]
  exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hCard).1.elim
    ⟨_, hilbertRestrictionInertia K Ω hw hσ⟩ 1)

/-- The decomposition subgroup above the coefficient prime acts trivially
on the Hilbert class field of the prime-conductor cyclotomic field. -/
theorem hilbertRestriction_eq_one_above_cyclotomic_prime
    (ℓ : ℕ) [Fact ℓ.Prime] [IsCyclotomicExtension {ℓ} ℚ K] (A : ValuationSubring Ω)
    (hℓ : A.valuation (ℓ : Ω) < 1) (σ : G K Ω) (hσ : σ ∈ Dec (F := K) A) :
    σ.restrictNormal H = 1 := by
  have hA : A ≠ ⊤ := fun ht => (places K Ω ℓ A).2.1 ht |>.2 hℓ
  obtain ⟨v, w, hv, hw, hWV⟩ := hilbertPlacesAt K Ω ℓ A hA
  have : w.asIdeal.LiesOver v.asIdeal := hWV
  have hP : (ℓ : 𝓞 K) ∈ v.asIdeal := ((places K Ω ℓ A).2.2.1 v hv).mp hℓ
  let m : Modulus K := Modulus.one
  have hn : ¬ v.asIdeal ∣ m.ideal := Modulus.not_dvd_one_ideal v
  have hClass : m.primeClass hn = 1 := by
    apply Modulus.classGroupEquiv.injective
    rw [Modulus.classGroupEquiv_primeClass, map_one]
    exact (ClassGroup.mk0_eq_one_iff _).mpr (cyclotomicPrimeAbovePrincipal ℓ K v hP)
  have hSplit : SplitsCompletely H v := (m.splitsCompletely_rayClassField_iff Ω hn).mpr hClass
  obtain ⟨hRam, hDeg⟩ := hSplit w hWV
  have hCard : Nat.card (MulAction.stabilizer (H ≃ₐ[K] H) w.asIdeal) = 1 := by
    rw [card_decompositionGroup v w, hRam, hDeg, one_mul]
  exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hCard).1.elim
    ⟨_, hilbertRestrictionStabilizes K Ω hw hσ⟩ 1)

/-- Restriction of absolute arithmetic Frobenius realizes the Artin map
on the corresponding prime ideal class. -/
theorem hilbertRestriction_of_isFrob (ℓ : ℕ) [Fact ℓ.Prime]
    (v : HeightOneSpectrum (𝓞 K)) (A : ValuationSubring Ω) (hv : IsPlaceOver A v)
    (σ : G K Ω) (hσ : IsFrob A (normV v) σ) :
    σ.restrictNormal H =
      hilbertClassFieldArtinEquiv K Ω (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) := by
  have hA : A ≠ ⊤ := by
    intro ht
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp v.ne_bot
    have hxΩ : algebraMap K Ω (x : K) ≠ 0 := (map_ne_zero _).mpr (by exact_mod_cast hx0)
    have hInv : A.valuation (algebraMap K Ω (x : K))⁻¹ ≤ 1 := by
      rw [A.valuation_le_one_iff, ht]
      exact ValuationSubring.mem_top _
    have h := lt_of_le_of_lt (mul_le_of_le_one_right' hInv) ((hv x).mpr hx)
    rw [← map_mul, mul_inv_cancel₀ hxΩ, map_one] at h
    exact (lt_irrefl _ h)
  obtain ⟨v', w, hv', hw, hWV⟩ := hilbertPlacesAt K Ω ℓ A hA
  have hSame : v'.asIdeal = v.asIdeal := by
    ext x
    rw [← hv', ← hv]
  have : w.asIdeal.LiesOver v.asIdeal := hSame ▸ hWV
  have : IsGaloisGroup (H ≃ₐ[K] H) (𝓞 K) (𝓞 H) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K H
  have hArith : IsArithFrobAt (𝓞 K) (σ.restrictNormal H) w.asIdeal := by
    intro x
    change (σ.restrictNormal H) • x - x ^ Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) ∈ w.asIdeal
    rw [← Ideal.over_def w.asIdeal v.asIdeal, ← hw]
    change A.valuation (algebraMap H Ω
      ((σ.restrictNormal H) (x : H) - (x : H) ^ normV v)) < 1
    rw [map_sub, map_pow, AlgEquiv.restrictNormal_commutes]
    exact hσ.2 _ ((A.valuation_le_one_iff _).2 (mem_of_isIntegral_int A x.isIntegral_coe.algebraMap))
  rw [hilbertClassFieldArtinEquiv_mk0 K Ω v w]
  have hi := hArith.mul_inv_mem_inertia (IsArithFrobAt.arithFrobAt (𝓞 K) (H ≃ₐ[K] H) w.asIdeal)
  have hRam := ((isUnramifiedIn_iff_ramificationIdx K H v).mp
    ((isUnramifiedEverywhere_hilbertClassField K Ω).1 v)) w (by infer_instance)
  have hBot : w.asIdeal.inertia (H ≃ₐ[K] H) = ⊥ :=
    Subgroup.eq_bot_of_card_eq _ ((natCard_inertia v w).trans hRam)
  rwa [hBot, Subgroup.mem_bot, mul_inv_eq_one] at hi

end

#print axioms hilbertRestriction_eq_one_of_inertia
#print axioms hilbertRestriction_eq_one_above_cyclotomic_prime
#print axioms hilbertRestriction_of_isFrob

end

end K124
