import StrictResidualSelmer
import Mathlib.FieldTheory.Finite.Basic
import Development.AbelianVarietyTheory.Proofs.FoundationProofs.ExistsDecompositionGroupCyclotomicCharacterZpowN

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124

open Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base

/-- The residual twist is nontrivial when its exponent is strictly between
zero and the order of the residue-field unit group. -/
theorem residualCharacterNontrivialOfWeight
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (e : ℕ) (he : 0 < e) (hWeight : e < ℓ - 1) :
    ∃ g : Ω ≃ₐ[ℚ] Ω, residualSelmerCharacter Ω ℓ e g ≠ 1 := by
  have hb : ∃ a : (ZMod ℓ)ˣ, a ^ e ≠ 1 := by
    by_contra h
    have hall : ∀ a : (ZMod ℓ)ˣ, a ^ e = 1 := fun a => by
      by_contra hne
      exact h ⟨a, hne⟩
    have hdvd := (FiniteField.forall_pow_eq_one_iff (ZMod ℓ) e).mp hall
    rw [ZMod.card] at hdvd
    exact (not_le_of_gt hWeight) (Nat.le_of_dvd he hdvd)
  obtain ⟨a, ha⟩ := hb
  let f : ℤ_[ℓ] →+* ZMod ℓ := PadicInt.toZMod
  let k : ℤ_[ℓ] := (a.val.val : ℤ_[ℓ])
  have hRed : f k = a.val := (map_natCast f _).trans (ZMod.natCast_zmod_val _)
  have hUnit : IsUnit k := by
    by_contra h
    have hMem : k ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := h
    rw [← PadicInt.ker_toZMod] at hMem
    have hZero : f k = 0 := hMem
    rw [hRed] at hZero
    exact a.ne_zero hZero
  let u : ℤ_[ℓ]ˣ := hUnit.unit
  let fUnits : ℤ_[ℓ]ˣ →* (ZMod ℓ)ˣ := Units.map f.toMonoidHom
  have hu : fUnits u = a := by
    apply Units.ext
    change f (hUnit.unit : ℤ_[ℓ]) = a.val
    rw [hUnit.unit_spec]
    exact hRed
  obtain ⟨A, hA⟩ := (UpperTheory.V.Chr.placesQ Ω).1 ℓ (Fact.out : ℓ.Prime)
  obtain ⟨g, _, hgu⟩ := GlobalTheory.CycInertia.cycZ_Ine_surjective Ω ℓ A hA u
  refine ⟨g, fun hg => ?_⟩
  have hMap := congrArg (fun b : (ZMod ℓ)ˣ => (b : ZMod ℓ))
    (map_zpow fUnits (cycZ ℚ Ω ℓ g) (-(e : ℤ)))
  change residualSelmerCharacter Ω ℓ e g =
    (((fUnits (cycZ ℚ Ω ℓ g)) ^ (-(e : ℤ)) : (ZMod ℓ)ˣ) : ZMod ℓ) at hMap
  rw [hg, hgu, hu] at hMap
  have hOne : a ^ (-(e : ℤ)) = 1 := Units.ext hMap.symm
  rw [zpow_neg, zpow_natCast, inv_eq_one] at hOne
  exact ha hOne

#print axioms residualCharacterNontrivialOfWeight

end K124
