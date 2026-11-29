import ResidualCharacterAtCoefficientPrime

namespace K124

noncomputable section

open Formalism.ConjugateSelfDual ReciprocityTheory.Gal

/-- Reduction of the untwisted cyclotomic character modulo the coefficient prime. -/
def rationalCyclotomicResidue (Ω : Type) [Field Ω] [CharZero Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] : (Ω ≃ₐ[ℚ] Ω) →* (ZMod ℓ)ˣ :=
  (Units.map (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ).toMonoidHom).comp (cycZ ℚ Ω ℓ)

def residualTwistOnUnits (ℓ : ℕ) (e : ℕ) : (ZMod ℓ)ˣ →* ZMod ℓ where
  toFun a := ((a ^ (-(e : ℤ)) : (ZMod ℓ)ˣ) : ZMod ℓ)
  map_one' := by rw [one_zpow, Units.val_one]
  map_mul' a b := by rw [mul_zpow, Units.val_mul]

theorem residualSelmerCharacter_eq_residueTwist
    (Ω : Type) [Field Ω] [CharZero Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (e : ℕ) (g : Ω ≃ₐ[ℚ] Ω) :
    residualSelmerCharacter Ω ℓ e g = residualTwistOnUnits ℓ e (rationalCyclotomicResidue Ω ℓ g) := by
  let f : ℤ_[ℓ]ˣ →* (ZMod ℓ)ˣ := Units.map (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ).toMonoidHom
  exact congrArg (fun a : (ZMod ℓ)ˣ => (a : ZMod ℓ))
    (map_zpow f (cycZ ℚ Ω ℓ g) (-(e : ℤ)))

theorem rationalCyclotomicResidue_surjective
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Surjective (rationalCyclotomicResidue Ω ℓ) := by
  intro a
  let k : ℤ_[ℓ] := (a.val.val : ℤ_[ℓ])
  have hk : PadicInt.toZMod k = a.val :=
    (map_natCast PadicInt.toZMod _).trans (ZMod.natCast_zmod_val _)
  have hUnit : IsUnit k := by
    by_contra h
    have hMem : k ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := h
    rw [← PadicInt.ker_toZMod] at hMem
    exact a.ne_zero (hk.symm.trans hMem)
  obtain ⟨A, hA⟩ := (UpperTheory.V.Chr.placesQ Ω).1 ℓ (Fact.out : ℓ.Prime)
  obtain ⟨g, _, hg⟩ := GlobalTheory.CycInertia.cycZ_Ine_surjective Ω ℓ A hA hUnit.unit
  refine ⟨g, Units.ext ?_⟩
  change PadicInt.toZMod (cycZ ℚ Ω ℓ g).val = a.val
  rw [hg, hUnit.unit_spec]
  exact hk

theorem rationalCyclotomicResidue_continuous
    (Ω : Type) [Field Ω] [CharZero Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    [TopologicalSpace (ZMod ℓ)] :
    Continuous (rationalCyclotomicResidue Ω ℓ) := by
  have hRed : Continuous (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) := by
    rw [continuous_def]
    intro U _
    rw [Metric.isOpen_iff]
    intro x hx
    have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
    refine ⟨(ℓ : ℝ) ^ (-(1 : ℤ)), zpow_pos hℓ _, fun y hy => ?_⟩
    change PadicInt.toZMod y ∈ U
    have hClose := (Metric.mem_ball.mp hy).le
    rw [dist_eq_norm] at hClose
    have hMem := (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) 1).mp hClose
    rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, sub_eq_zero] at hMem
    rwa [hMem]
  have hUnits : Continuous (Units.map (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ).toMonoidHom) :=
    hRed.units_map _
  exact hUnits.comp (continuous_cycZ ℚ Ω ℓ)

#print axioms residualSelmerCharacter_eq_residueTwist
#print axioms rationalCyclotomicResidue_surjective
#print axioms rationalCyclotomicResidue_continuous

end

end K124
