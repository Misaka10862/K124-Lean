import ResidualSelmerAbove83
import ResidualLocalCoboundary
import Mathlib.Topology.Instances.ZMod

namespace K124

open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.SmallClassNumbers

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- A nonzero equivariant character of the cyclotomic kernel that kills
inertia and decomposition above the coefficient prime gives a nonzero
class in the actual strict Selmer group. -/
theorem notVanishOfCyclotomicKernelCharacterAbove83
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (h83 : 83 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (f : (rationalCyclotomicResidue Ω ℓ).ker →* Multiplicative (ZMod ℓ))
    (hf : Continuous fun h => (f h).toAdd)
    (hEquiv : ∀ g h, (f (conjugateInKernel (rationalCyclotomicResidue Ω ℓ) g h)).toAdd =
      residualSelmerCharacter Ω ℓ 62 g * (f h).toAdd)
    (hI : ∀ (A : ValuationSubring Ω) (h : (rationalCyclotomicResidue Ω ℓ).ker),
      h.val ∈ Ine (F := ℚ) A → (f h).toAdd = 0)
    (hEll : ∀ (A : ValuationSubring Ω), A.valuation (ℓ : Ω) < 1 →
      ∀ h : (rationalCyclotomicResidue Ω ℓ).ker, h.val ∈ Dec (F := ℚ) A → (f h).toAdd = 0)
    (h₀ : (rationalCyclotomicResidue Ω ℓ).ker) (hnz : (f h₀).toAdd ≠ 0) :
    ¬ Vanish Ω ℓ c 62 := by
  classical
  let π := rationalCyclotomicResidue Ω ℓ
  let χ := residualTwistOnUnits ℓ 62
  obtain ⟨s, hs⟩ := (rationalCyclotomicResidue_surjective Ω ℓ).hasRightInverse
  let z := descendKernelHom π s hs χ f
  have hChar (g : Ω ≃ₐ[ℚ] Ω) : residualSelmerCharacter Ω ℓ 62 g = χ (π g) :=
    residualSelmerCharacter_eq_residueTwist Ω ℓ 62 g
  have hCont : Continuous z :=
    descendKernelHomContinuous π s hs χ f (rationalCyclotomicResidue_continuous Ω ℓ) hf
  have hz := descendKernelHomCocycle π s hs χ f
  have hCard : (Fintype.card (ZMod ℓ)ˣ : ZMod ℓ) ≠ 0 := by
    rw [ZMod.card_units]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr fun hd =>
      (not_le_of_gt (by omega : ℓ - 1 < ℓ)) (Nat.le_of_dvd (by omega) hd)
  have hRestr (h : π.ker) : z h.val = (f h).toAdd :=
    descendKernelHomRestricts π s hs χ f hCard (fun g a => by rw [← hChar]; exact hEquiv g a) h
  have hLocal (D : Subgroup (Ω ≃ₐ[ℚ] Ω)) (hD : ∀ h : π.ker, h.val ∈ D → (f h).toAdd = 0) :
      ∃ m, ∀ g ∈ D, z g = residualSelmerCharacter Ω ℓ 62 g * m - m := by
    simp only [hChar]
    exact residualLocalCoboundaryOfProjection π χ D z hz fun g hg hπ => by
      let a : π.ker := ⟨g, MonoidHom.mem_ker.mpr hπ⟩
      exact (hRestr a).trans (hD a hg)
  refine notVanishOfResidualAbove83 Ω ℓ h83 c hc z hCont (fun g h => by rw [hChar]; exact hz g h)
    (fun A hA => hLocal _ (hEll A hA)) (fun A => hLocal _ (hI A)) h₀.val ?_ ?_
  · rwa [hRestr h₀]
  · rw [hChar, MonoidHom.mem_ker.mp h₀.property, map_one]

/-- The large-prime specialization of the weight-62 comparison. -/
theorem notVanishOfCyclotomicKernelCharacter62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hLarge : 2 ^ 31 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (f : (rationalCyclotomicResidue Ω ℓ).ker →* Multiplicative (ZMod ℓ))
    (hf : Continuous fun h => (f h).toAdd)
    (hEquiv : ∀ g h, (f (conjugateInKernel (rationalCyclotomicResidue Ω ℓ) g h)).toAdd =
      residualSelmerCharacter Ω ℓ 62 g * (f h).toAdd)
    (hI : ∀ (A : ValuationSubring Ω) (h : (rationalCyclotomicResidue Ω ℓ).ker),
      h.val ∈ Ine (F := ℚ) A → (f h).toAdd = 0)
    (hEll : ∀ (A : ValuationSubring Ω), A.valuation (ℓ : Ω) < 1 →
      ∀ h : (rationalCyclotomicResidue Ω ℓ).ker, h.val ∈ Dec (F := ℚ) A → (f h).toAdd = 0)
    (h₀ : (rationalCyclotomicResidue Ω ℓ).ker) (hnz : (f h₀).toAdd ≠ 0) :
    ¬ Vanish Ω ℓ c 62 :=
  notVanishOfCyclotomicKernelCharacterAbove83 Ω ℓ (by omega) c hc f hf hEquiv hI hEll h₀ hnz

#print axioms notVanishOfCyclotomicKernelCharacterAbove83
#print axioms notVanishOfCyclotomicKernelCharacter62

end K124
