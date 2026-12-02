import CMIdealNorm
import ClassGroupIdealTransport
import NsmulQuotientInjection
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.NumberTheory.NumberField.ClassNumber

namespace K124
open NumberField NumberField.IsCMField
open scoped nonZeroDivisors
noncomputable section

variable (K : Type) [Field K] [NumberField K] [IsCMField K]
local notation "F" => maximalRealSubfield K

/-- Extension from the maximal real subfield contains the norm product
of an ideal class with its conjugate. -/
theorem cmClassNormProductInRange (a : ClassGroup (𝓞 K)) :
    a * ClassGroup.mulEquiv (ringOfIntegersComplexConj K).toRingEquiv a ∈
      (ClassGroup.extendedHom (𝓞 F) (𝓞 K)).range := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective a
  let e := (ringOfIntegersComplexConj K).toRingEquiv
  let J : (Ideal (𝓞 F))⁰ := ⟨Ideal.relNorm (𝓞 F) I.val,
    mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp I.2)
      (Ideal.relNorm_eq_bot_iff.mp h))⟩
  let D : (Ideal (𝓞 K))⁰ := ⟨I.val.map e.toRingHom,
    mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp I.2)
      ((Ideal.map_eq_bot_iff_of_injective e.injective).mp h))⟩
  refine ⟨ClassGroup.mk0 J, ?_⟩
  rw [ClassGroup.extendedHom_mk0, classGroupMulEquiv_mk0 e I D rfl, ← map_mul]
  apply congrArg ClassGroup.mk0
  exact Subtype.ext (cm_map_relNorm K I.val)

def cmClassConjugation : Additive (ClassGroup (𝓞 K)) →+ Additive (ClassGroup (𝓞 K)) :=
  (ClassGroup.mulEquiv (ringOfIntegersComplexConj K).toRingEquiv).toMonoidHom.toAdditive

theorem cmClassNumber_smul_trace (a : Additive (ClassGroup (𝓞 K))) :
    classNumber F • (a + cmClassConjugation K a) = 0 := by
  change (a.toMul * ClassGroup.mulEquiv (ringOfIntegersComplexConj K).toRingEquiv a.toMul) ^
    classNumber F = 1
  obtain ⟨b,hb⟩ := cmClassNormProductInRange K a.toMul
  rw [← hb, ← map_pow]
  change ClassGroup.extendedHom (𝓞 F) (𝓞 K) (b ^ Fintype.card (ClassGroup (𝓞 F))) = 1
  rw [pow_card_eq_one, map_one]

/-- A conjugation-fixed residue class vanishes when the odd prime is
coprime to the class number of the maximal real subfield. -/
theorem cmFixedResidueClass_eq_zero (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hplus : ¬ p ∣ classNumber F) (v : NsmulQuotient p (Additive (ClassGroup (𝓞 K))))
    (hfix : nsmulQuotientMap p (cmClassConjugation K) v = v) : v = 0 := by
  let A := Additive (ClassGroup (𝓞 K))
  let q : A →+ NsmulQuotient p A := QuotientAddGroup.mk' (p • AddMonoidHom.id A).range
  let : Module (ZMod p) (NsmulQuotient p A) :=
    QuotientAddGroup.zmodModule (fun x => ⟨x, by simp⟩)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (p • AddMonoidHom.id A).range v
  change q (cmClassConjugation K a) = q a at hfix
  have h := congrArg q (cmClassNumber_smul_trace K a)
  rw [map_nsmul, map_add, map_zero, hfix, ← two_nsmul] at h
  have hscalar : ((classNumber F : ℕ) : ZMod p) • (((2 : ℕ) : ZMod p) • q a) = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul] using h
  have hn : (classNumber F : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hplus
  have htwo : ((2 : ℕ) : ZMod p) ≠ 0 := by
    exact mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have cancel (u : ZMod p) (hu : u ≠ 0) (w : NsmulQuotient p A) (hw : u • w = 0) : w = 0 := by
    calc
      w = (u⁻¹ * u) • w := by rw [inv_mul_cancel₀ hu, one_smul]
      _ = 0 := by rw [mul_smul, hw, smul_zero]
  exact cancel _ htwo _ (cancel _ hn _ hscalar)

#print axioms cmClassNormProductInRange
#print axioms cmFixedResidueClass_eq_zero
end
end K124
