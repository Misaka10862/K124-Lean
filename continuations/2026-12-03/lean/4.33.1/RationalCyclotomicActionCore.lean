import ReciprocityTheory.GaloisValuations.Global
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

namespace K124
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal
noncomputable section

/-- Reduction of the untwisted cyclotomic character modulo the coefficient prime. -/
def rationalCyclotomicResidue (Ω : Type) [Field Ω] [CharZero Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] : (Ω ≃ₐ[ℚ] Ω) →* (ZMod ℓ)ˣ :=
  (Units.map (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ).toMonoidHom).comp (cycZ ℚ Ω ℓ)

variable (ℓ : ℕ) [Fact ℓ.Prime]

private theorem padicFirstReductionVal (u : ℤ_[ℓ]) :
    (PadicInt.toZModPow 1 u).val = (PadicInt.toZMod u).val := by
  have h := PadicInt.toZMod_spec u
  rw [ZMod.cast_eq_val, PadicInt.maximalIdeal_eq_span_p, ← pow_one (ℓ : ℤ_[ℓ]),
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast] at h
  rw [h, ZMod.val_natCast_of_lt]
  simpa only [pow_one] using ZMod.val_lt (PadicInt.toZMod u)

theorem rationalResiduePrimitiveRoot
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (σ : G ℚ Ω) {ζ : Ω} (hζ : IsPrimitiveRoot ζ ℓ) :
    σ ζ = ζ ^ (rationalCyclotomicResidue Ω ℓ σ).val.val := by
  have h := cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ
    (show ζ ^ ℓ ^ 1 = 1 by simpa only [pow_one] using hζ.pow_eq_one)
  rw [padicFirstReductionVal ℓ] at h
  exact h


/-- On an actual prime cyclotomic intermediate field, the restriction of a
rational automorphism gives the same unit as the mod-prime cyclotomic character. -/
theorem rationalResidue_eq_galEquivZMod {Ω : Type} [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] (C : IntermediateField ℚ Ω) [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (g : G ℚ Ω) : rationalCyclotomicResidue Ω ℓ g =
    IsCyclotomicExtension.Rat.galEquivZMod ℓ C (g.restrictNormal C) := by
  let ζ := IsCyclotomicExtension.zeta ℓ ℚ C
  have hζ : IsPrimitiveRoot ζ ℓ := IsCyclotomicExtension.zeta_spec ℓ ℚ C
  let e := algebraMap C Ω
  have hζ' := hζ.map_of_injective e.injective
  apply Units.ext
  apply ZMod.val_injective
  apply hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← rationalResiduePrimitiveRoot ℓ g hζ', ← map_pow,
    ← IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq ℓ C (g.restrictNormal C) hζ.pow_eq_one]
  exact (AlgEquiv.restrictNormal_commutes g C ζ).symm

/-- Surjectivity follows already from the finite cyclotomic extension over ℚ.
This agrees with the original rational character, not just its kernel. -/
theorem rationalCyclotomicResidue_surjective
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (p : ℕ) [Fact p.Prime] :
    Function.Surjective (rationalCyclotomicResidue Ω p) := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  let : Algebra.IsIntegral ℚ Ω := Algebra.isAlgebraic_iff_isIntegral.mp
    (IsAlgClosure.isAlgebraic (R := ℚ) (K := Ω))
  let : IsGalois ℚ Ω := IsAlgClosure.isGalois ℚ Ω
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {p}) Ω Ω
    (Set.mem_singleton p) (Fact.out : p.Prime).ne_zero
  let C : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {ζ}
  let : IsCyclotomicExtension {p} ℚ C := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : NumberField C := IsCyclotomicExtension.numberField {p} ℚ C
  let : IsGalois ℚ C := IsCyclotomicExtension.isGalois {p} ℚ C
  intro a
  let h := (IsCyclotomicExtension.Rat.galEquivZMod p C).symm a
  refine ⟨h.liftNormal Ω, ?_⟩
  rw [rationalResidue_eq_galEquivZMod p C, AlgEquiv.restrict_liftNormal]
  exact (IsCyclotomicExtension.Rat.galEquivZMod p C).apply_symm_apply a

#print axioms rationalResidue_eq_galEquivZMod
#print axioms rationalCyclotomicResidue_surjective
end
end K124
