import SelmerCoefficientTransport
import SelmerTorsionLift
import Mathlib.Algebra.Field.ZMod

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124

open Formalism.ConjugateSelfDual Formalism.GaloisCohomology ReciprocityTheory.Gal
  UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.SmallClassNumbers

noncomputable section

private def integralTwist (Ω : Type) [Field Ω] [CharZero Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (e : ℕ) (g : Ω ≃ₐ[ℚ] Ω) : ℤ_[ℓ] :=
  ((cyclotomicCharacter Ω ℓ g.toRingEquiv ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])

def residualSelmerCharacter (Ω : Type) [Field Ω] [CharZero Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (e : ℕ) (g : Ω ≃ₐ[ℚ] Ω) : ZMod ℓ :=
  PadicInt.toZMod (integralTwist Ω ℓ e g)

private theorem twistFixedPointZero {ℓ : ℕ} [Fact ℓ.Prime]
    (c : Coef ℓ) (u : ℤ_[ℓ]) (hu : PadicInt.toZMod u ≠ 1) (m : QO ℓ c.O)
    (hm : u • m = m) : m = 0 := by
  have hUnit : IsUnit (u - 1) := by
    by_contra hNot
    have hMem : u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      change ¬ IsUnit (u - 1)
      exact hNot
    rw [← PadicInt.ker_toZMod] at hMem
    change PadicInt.toZMod (u - 1) = 0 at hMem
    rw [map_sub, map_one] at hMem
    exact hu (sub_eq_zero.mp hMem)
  have hZero : (u - 1) • m = 0 := by rw [sub_smul, hm, one_smul, sub_self]
  obtain ⟨v, hv⟩ := hUnit
  rw [← hv] at hZero
  have h := congrArg (fun x : QO ℓ c.O => ((v⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x) hZero
  rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, smul_zero] at h
  exact h

/-- A residual cocycle with a nonzero value in the character kernel gives
a nonzero class for the actual strict Selmer predicate, provided its
lift satisfies the two displayed local conditions. -/
theorem notVanishOfLiftedResidualCocycle
    (Ω : Type) [Field Ω] [CharZero Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (e : ℕ) (c : Coef ℓ)
    [TopologicalSpace (ZMod ℓ)] [DiscreteTopology (ZMod ℓ)]
    (i : ZMod ℓ →+ QO ℓ c.O) (hi : Function.Injective i)
    (hRange : ∀ m : QO ℓ c.O, ℓ • m = 0 ↔ ∃ a, i a = m)
    (hAction : ∀ (u : ℤ_[ℓ]) (a : ZMod ℓ), u • i a = i (PadicInt.toZMod u * a))
    (z : (Ω ≃ₐ[ℚ] Ω) → ZMod ℓ) (hzCont : Continuous z)
    (hz : ∀ g h, z (g * h) = z g + residualSelmerCharacter Ω ℓ e g * z h)
    (hD : ∀ A : ValuationSubring Ω, A.valuation ((ℓ * 2 : ℕ) : Ω) < 1 →
      ∃ m, ∀ g ∈ A.decompositionSubgroup ℚ, i (z g) = chi Ω ℓ c e g • m - m)
    (hI : ∀ A : ValuationSubring Ω, ∃ m, ∀ g ∈ A.decompositionSubgroup ℚ,
      (∀ x, A.valuation x ≤ 1 → A.valuation (g x - x) < 1) →
      i (z g) = chi Ω ℓ c e g • m - m)
    (g₁ : Ω ≃ₐ[ℚ] Ω) (hg₁ : residualSelmerCharacter Ω ℓ e g₁ ≠ 1)
    (g₀ : Ω ≃ₐ[ℚ] Ω) (hg₀ : z g₀ ≠ 0) (hgTriv : residualSelmerCharacter Ω ℓ e g₀ = 1) :
    ¬ Vanish Ω ℓ c e := by
  let ρ : (Ω ≃ₐ[ℚ] Ω) → QO ℓ c.O →+ QO ℓ c.O := fun g =>
    { toFun := fun m => chi Ω ℓ c e g • m
      map_zero' := smul_zero _
      map_add' := fun x y => smul_add _ x y }
  have hScaled (g : Ω ≃ₐ[ℚ] Ω) (m : QO ℓ c.O) :
      ρ g m = integralTwist Ω ℓ e g • m := by
    change algebraMap ℤ_[ℓ] c.O (integralTwist Ω ℓ e g) • m = _
    exact IsScalarTower.algebraMap_smul c.O _ _
  have hEquivariant (g : Ω ≃ₐ[ℚ] Ω) (a : ZMod ℓ) :
      ρ g (i a) = i (residualSelmerCharacter Ω ℓ e g * a) :=
    (hScaled _ _).trans (hAction _ _)
  have hInv (m : QO ℓ c.O) (hm : ∀ g, ρ g m = m) : m = 0 :=
    twistFixedPointZero c (integralTwist Ω ℓ e g₁) hg₁ m ((hScaled g₁ m).symm.trans (hm g₁))
  intro hV
  apply noGlobalCoboundaryOfTorsionImage ℓ (residualSelmerCharacter Ω ℓ e) ρ i hi hEquivariant
    (fun a => (hRange _).mpr ⟨a, rfl⟩) (fun m => (hRange m).mp) hInv z g₀ hg₀ hgTriv
  exact hV (i ∘ z) ((continuous_of_discreteTopology : Continuous i).comp hzCont)
    (fun g h => by
      change i (z (g * h)) = i (z g) + ρ g (i (z h))
      rw [hz, map_add, hEquivariant]) hD hI

#print axioms notVanishOfLiftedResidualCocycle

end

end K124
