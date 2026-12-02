import RationalCyclotomicActionCore
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.Cyclotomic.Basic

namespace K124

open Formalism.ConjugateSelfDual ReciprocityTheory.Gal

private theorem reductionEqOne_iff_powOne {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]) :
    PadicInt.toZMod u = 1 ↔ PadicInt.toZModPow 1 u = 1 := by
  calc
    PadicInt.toZMod u = 1 ↔ u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    _ ↔ PadicInt.toZModPow 1 u = 1 := by
      rw [PadicInt.maximalIdeal_eq_span_p, ← pow_one (ℓ : ℤ_[ℓ]), ← PadicInt.ker_toZModPow,
        RingHom.mem_ker, map_sub, map_one, sub_eq_zero]

/-- The untwisted mod-`ℓ` character has as kernel the absolute Galois
subgroup of the `ℓ`th cyclotomic field inside the chosen closure. -/
theorem rationalCyclotomicKernel_eq_fixingSubgroup
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (C : IntermediateField ℚ Ω) [hCyclo : IsCyclotomicExtension {ℓ} ℚ C] :
    (rationalCyclotomicResidue Ω ℓ).ker = C.fixingSubgroup := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  let ζ : Ω := algebraMap C Ω (IsCyclotomicExtension.zeta ℓ ℚ C)
  have hζ : IsPrimitiveRoot ζ ℓ := (IsCyclotomicExtension.zeta_spec ℓ ℚ C).map_of_injective
    (algebraMap C Ω).injective
  have hC : C = IntermediateField.adjoin ℚ {ζ} :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin ℓ ℚ Ω C hζ).mp hCyclo
  ext g
  rw [MonoidHom.mem_ker, hC, IntermediateField.mem_fixingSubgroup_iff]
  have hSingle : (∀ x ∈ IntermediateField.adjoin ℚ {ζ}, g x = x) ↔ g ζ = ζ := by
    simpa only [AlgEquiv.smul_def, Set.mem_singleton_iff, forall_eq] using
      (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ (S := {ζ}) g)
  rw [hSingle]
  let x := (cycZ ℚ Ω ℓ g).val
  have hRed : rationalCyclotomicResidue Ω ℓ g = 1 ↔ PadicInt.toZMod x = 1 :=
    ⟨congrArg (fun b : (ZMod ℓ)ˣ => b.val), fun h => Units.ext h⟩
  rw [hRed, reductionEqOne_iff_powOne]
  have hSpec : g ζ = ζ ^ (PadicInt.toZModPow 1 x).val := by
    exact cyclotomicCharacter.spec ℓ g.toRingEquiv ζ (by simpa only [pow_one] using hζ.pow_eq_one)
  rw [hSpec]
  have hNotOne : ℓ ^ 1 ≠ 1 := by simpa only [pow_one] using (Fact.out : ℓ.Prime).ne_one
  have hOne : (1 : ZMod (ℓ ^ 1)).val = 1 := ZMod.val_one'' hNotOne
  constructor
  · intro h
    rw [h, hOne, pow_one]
  · intro h
    apply ZMod.val_injective
    rw [hOne]
    apply hζ.pow_inj
    · simpa only [pow_one] using (ZMod.val_lt (PadicInt.toZModPow 1 x))
    · exact (Fact.out : ℓ.Prime).one_lt
    · exact h.trans (pow_one ζ).symm

#print axioms rationalCyclotomicKernel_eq_fixingSubgroup

end K124
