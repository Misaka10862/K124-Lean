import ResidualSelmerAbove83
import WeightAboveFive62

namespace K124

set_option maxRecDepth 12000

set_option maxHeartbeats 1200000

open NumberField Formalism.ConjugateSelfDual Formalism.GaloisCohomology
  ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
  UpperTheory.V.SmallClassNumbers

/-- An unramified residual cocycle whose coefficient-prime restriction is
trivial gives a strict Selmer class in the divisible coefficient module. -/
theorem notVanishOfResidualAboveFive
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hFive : 5 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    [TopologicalSpace (ZMod ℓ)] [DiscreteTopology (ZMod ℓ)]
    (z : (Ω ≃ₐ[ℚ] Ω) → ZMod ℓ) (hzCont : Continuous z)
    (hz : ∀ g h, z (g * h) = z g + residualSelmerCharacter Ω ℓ 62 g * z h)
    (hEll : ∀ A : ValuationSubring Ω, A.valuation (ℓ : Ω) < 1 →
      ∃ m, ∀ g ∈ Dec (F := ℚ) A, z g = residualSelmerCharacter Ω ℓ 62 g * m - m)
    (hI : ∀ A : ValuationSubring Ω, ∃ m, ∀ g ∈ Ine (F := ℚ) A,
      z g = residualSelmerCharacter Ω ℓ 62 g * m - m)
    (g₀ : Ω ≃ₐ[ℚ] Ω) (hg₀ : z g₀ ≠ 0) (hgTriv : residualSelmerCharacter Ω ℓ 62 g₀ = 1) :
    ¬ Vanish Ω ℓ c 62 := by
  obtain ⟨i, hi, hRange, hAction⟩ := residualEmbedsInBaseSelmerCoefficients c hc
  obtain ⟨g₁, hg₁⟩ := residualCharacterNontrivialAboveFive62 Ω ℓ hFive
  have hEquiv (g : Ω ≃ₐ[ℚ] Ω) (m : ZMod ℓ) :
      i (residualSelmerCharacter Ω ℓ 62 g * m) = chi Ω ℓ c 62 g • i m := by
    let u : ℤ_[ℓ] := ((cycZ ℚ Ω ℓ g ^ (-(62 : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
    change i (PadicInt.toZMod u * m) = (algebraMap ℤ_[ℓ] c.O u) • i m
    rw [IsScalarTower.algebraMap_smul, hAction]
  have hLift (g : Ω ≃ₐ[ℚ] Ω) (m : ZMod ℓ)
      (h : z g = residualSelmerCharacter Ω ℓ 62 g * m - m) :
      i (z g) = chi Ω ℓ c 62 g • i m - i m := by
    rw [h, map_sub, hEquiv]
  have hwCont : Continuous (i ∘ z) := continuous_of_discreteTopology.comp hzCont
  have hw (g h : Ω ≃ₐ[ℚ] Ω) : i (z (g * h)) = i (z g) + chi Ω ℓ c 62 g • i (z h) := by
    rw [hz, map_add, hEquiv]
  refine notVanishOfLiftedResidualCocycle Ω ℓ 62 c i hi hRange hAction z hzCont hz ?_ ?_
    g₁ hg₁ g₀ hg₀ hgTriv
  · intro A hA
    by_cases h : A.valuation (ℓ : Ω) < 1
    · obtain ⟨m, hm⟩ := hEll A h
      exact ⟨i m, fun g hg => hLift g m (hm g hg)⟩
    · have hEq : A.valuation (ℓ : Ω) = 1 :=
        le_antisymm ((A.valuation_le_one_iff _).mpr (natCast_mem A ℓ)) (le_of_not_gt h)
      rw [Nat.cast_mul, map_mul, hEq, one_mul] at hA
      refine baseSelmerCoboundaryAtTwo62 Ω ℓ (by omega) c hc (i ∘ z) hwCont hw A hA ?_
      intro g hg
      obtain ⟨m, hm⟩ := hI A
      have hUnit : cycZ ℚ Ω ℓ g = 1 := MonoidHom.mem_ker.mp ((places ℚ Ω ℓ A).2.2.2 h hg)
      have hTrivial : residualSelmerCharacter Ω ℓ 62 g = 1 := by
        rw [residualSelmerCharacter_eq_residueTwist]
        change residualTwistOnUnits ℓ 62
          (Units.map (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ).toMonoidHom (cycZ ℚ Ω ℓ g)) = 1
        rw [hUnit, map_one, map_one]
      change i (z g) = 0
      rw [hm g hg, hTrivial, one_mul, sub_self, map_zero]
  · intro A
    obtain ⟨m, hm⟩ := hI A
    exact ⟨i m, fun g hg hgi => hLift g m (hm g ⟨hg, hgi⟩)⟩

#print axioms notVanishOfResidualAboveFive

end K124
