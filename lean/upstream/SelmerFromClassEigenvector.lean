import EquivariantClassDual
import SelmerFromPrimeClassAction
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Group.TypeTags.Hom

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual
  UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.SmallClassNumbers
open scoped Pointwise

noncomputable section

variable (ℓ : ℕ) (K : Type) [Field K] [NumberField K]

private def classGroupMultiples : AddSubgroup (Additive (ClassGroup (𝓞 K))) :=
  (ℓ • AddMonoidHom.id (Additive (ClassGroup (𝓞 K)))).range

/-- The quotient of the ideal class group by multiplication by the
coefficient characteristic, written additively. -/
def ClassGroupModPrime : Type :=
  Additive (ClassGroup (𝓞 K)) ⧸ classGroupMultiples ℓ K

instance : AddCommGroup (ClassGroupModPrime ℓ K) :=
  inferInstanceAs (AddCommGroup (Additive (ClassGroup (𝓞 K)) ⧸ classGroupMultiples ℓ K))

instance : Module (ZMod ℓ) (ClassGroupModPrime ℓ K) :=
  QuotientAddGroup.zmodModule (fun x => ⟨x, by simp⟩)

def classGroupResidue : Additive (ClassGroup (𝓞 K)) →+ ClassGroupModPrime ℓ K :=
  QuotientAddGroup.mk' (classGroupMultiples ℓ K)

omit [NumberField K] in
theorem classGroupResidue_surjective : Function.Surjective (classGroupResidue ℓ K) :=
  QuotientAddGroup.mk'_surjective (classGroupMultiples ℓ K)

/-- A nonzero weight-`(-62)` eigenvector of the mod-prime ideal class group
gives a nonzero strict Selmer class. The action is characterized on the
prime ideal classes by transport under cyclotomic automorphisms. -/
theorem notVanishOfClassEigenvectorAbove83
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    [Fact ℓ.Prime] (C : IntermediateField ℚ Ω) [NumberField C]
    [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (h83 : 83 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (ρ : (ZMod ℓ)ˣ →* ClassGroupModPrime ℓ C ≃ₗ[ZMod ℓ] ClassGroupModPrime ℓ C)
    (hAction : ∀ (g : Ω ≃ₐ[ℚ] Ω) (v : HeightOneSpectrum (𝓞 C)),
      classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass ((g.restrictNormal C) • v))) =
        ρ (rationalCyclotomicResidue Ω ℓ g) (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass v))))
    (v : ClassGroupModPrime ℓ C) (hv : v ≠ 0)
    (hWeight : ∀ a : (ZMod ℓ)ˣ, ρ a v = (((a ^ (-(62 : ℤ))) : (ZMod ℓ)ˣ) : ZMod ℓ) • v) :
    ¬ Vanish Ω ℓ c 62 := by
  let χ : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ :=
    { toFun := fun a => a ^ (-(62 : ℤ))
      map_one' := one_zpow _
      map_mul' := fun a b => by rw [mul_zpow] }
  have hCard : (Fintype.card (ZMod ℓ)ˣ : ZMod ℓ) ≠ 0 := by
    rw [ZMod.card_units]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr fun hd =>
      (not_le_of_gt (by omega : ℓ - 1 < ℓ)) (Nat.le_of_dvd (by omega) hd)
  obtain ⟨f, hf, hEquiv⟩ := existsEquivariantClassDual ρ χ hCard v hv hWeight
  let q := classGroupResidue ℓ C
  let η := (f.toAddMonoidHom.comp q).toMultiplicativeRight
  have hnz : η ≠ 1 := by
    obtain ⟨x, hx⟩ := classGroupResidue_surjective ℓ C v
    intro h
    have hValue := congrArg (fun m : ClassGroup (𝓞 C) →* Multiplicative (ZMod ℓ) =>
      (m x.toMul).toAdd) h
    change f (classGroupResidue ℓ C x) = 0 at hValue
    rw [hx, hf] at hValue
    exact one_ne_zero hValue
  refine notVanishOfPrimeClassActionAbove83 Ω ℓ C h83 c hc η hnz fun g w => ?_
  change f (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass ((g.restrictNormal C) • w)))) =
    residualSelmerCharacter Ω ℓ 62 g * f (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass w)))
  rw [hAction, hEquiv, residualSelmerCharacter_eq_residueTwist]
  rfl

/-- The large-prime specialization of the weight-62 comparison. -/
theorem notVanishOfClassEigenvector62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    [Fact ℓ.Prime] (C : IntermediateField ℚ Ω) [NumberField C]
    [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (hLarge : 2 ^ 31 < ℓ) (c : Coef ℓ) (hc : c.O = ⊥)
    (ρ : (ZMod ℓ)ˣ →* ClassGroupModPrime ℓ C ≃ₗ[ZMod ℓ] ClassGroupModPrime ℓ C)
    (hAction : ∀ (g : Ω ≃ₐ[ℚ] Ω) (v : HeightOneSpectrum (𝓞 C)),
      classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass ((g.restrictNormal C) • v))) =
        ρ (rationalCyclotomicResidue Ω ℓ g) (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass v))))
    (v : ClassGroupModPrime ℓ C) (hv : v ≠ 0)
    (hWeight : ∀ a : (ZMod ℓ)ˣ, ρ a v = (((a ^ (-(62 : ℤ))) : (ZMod ℓ)ˣ) : ZMod ℓ) • v) :
    ¬ Vanish Ω ℓ c 62 :=
  notVanishOfClassEigenvectorAbove83 ℓ Ω C (by omega) c hc ρ hAction v hv hWeight

#print axioms notVanishOfClassEigenvectorAbove83
#print axioms notVanishOfClassEigenvector62

end

end K124
