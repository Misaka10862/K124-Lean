/- Native 4.34.1 port for the rank attachment. -/
import QuillenOverLayerEquivalence
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Order.Interval.Basic
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-! Tensoring with the fraction field identifies the layers of an integral Quillen
roof with intervals of linear subspaces of the associated rational vector space. -/

namespace K124.QuillenFreeZ
open CategoryTheory Module
open scoped TensorProduct nonZeroDivisors
noncomputable section

abbrev RationalSpace (P : QuillenFreeZ) := ℚ ⊗[ℤ] ModuleAt P
abbrev RationalLayer (P : QuillenFreeZ) := NonemptyInterval (Submodule ℚ (RationalSpace P))

namespace IntegralLayer
variable {P : QuillenFreeZ}

private abbrev iota (P : QuillenFreeZ) := TensorProduct.mk ℤ ℚ (ModuleAt P) 1
private abbrev extend (S : Submodule ℤ (ModuleAt P)) : Submodule ℚ (RationalSpace P) :=
  S.localized' ℚ (nonZeroDivisors ℤ) (iota P)
private abbrev contract (S : Submodule ℚ (RationalSpace P)) : Submodule ℤ (ModuleAt P) :=
  (S.restrictScalars ℤ).comap (iota P)

private theorem contract_extend (S : Submodule ℤ (ModuleAt P))
    (hs : ∀ n : ℤ, n ≠ 0 → ∀ x, n • x ∈ S → x ∈ S) : contract (extend S) = S := by
  apply le_antisymm _ ((Submodule.localized'gi ℚ (nonZeroDivisors ℤ) (iota P)).gc.le_u_l S)
  intro x hx
  obtain ⟨m,hm,s,he⟩ := hx
  have hfm : iota P m = iota P (s.val • x) := by
    rw [map_smul]
    exact IsLocalizedModule.mk'_eq_iff.mp he
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors ℤ) (iota P)).mp hfm
  apply hs s.val (mem_nonZeroDivisors_iff_ne_zero.mp s.property) x
  apply hs t.val (mem_nonZeroDivisors_iff_ne_zero.mp t.property) _
  exact ht ▸ S.smul_mem t.val hm

private theorem contract_saturated (S : Submodule ℚ (RationalSpace P)) (n : ℤ)
    (hn : n ≠ 0) (x : ModuleAt P) (hx : n • x ∈ contract S) : x ∈ contract S := by
  change iota P (n • x) ∈ S at hx
  rw [map_smul, ← algebraMap_smul ℚ] at hx
  have hneq : (algebraMap ℤ ℚ n) ≠ 0 := by
    change (n : ℚ) ≠ 0
    exact_mod_cast hn
  exact (S.smul_mem_iff hneq).mp hx

/-- Intersect with the integral lattice to recover a canonical inverse to rational span. -/
def rationalOrderIso (P : QuillenFreeZ) : IntegralLayer P ≃o RationalLayer P where
  toFun I := ⟨⟨extend I.lo, extend I.hi⟩,
      (Submodule.localized'gi ℚ (nonZeroDivisors ℤ) (iota P)).gc.monotone_l I.le⟩
  invFun J := ⟨contract J.fst, contract J.snd,
      (Submodule.localized'gi ℚ (nonZeroDivisors ℤ) (iota P)).gc.monotone_u J.fst_le_snd,
      contract_saturated J.fst, contract_saturated J.snd⟩
  left_inv I := IntegralLayer.ext (contract_extend I.lo I.lo_sat) (contract_extend I.hi I.hi_sat)
  right_inv J := NonemptyInterval.toProd_injective
    (Prod.ext ((Submodule.localized'gi ℚ (nonZeroDivisors ℤ) (iota P)).l_u_eq J.fst)
      ((Submodule.localized'gi ℚ (nonZeroDivisors ℤ) (iota P)).l_u_eq J.snd))
  map_rel_iff' {I J} := by
    let gc := (Submodule.localized'gi ℚ (nonZeroDivisors ℤ) (iota P)).gc
    change (extend J.lo ≤ extend I.lo ∧ extend I.hi ≤ extend J.hi) ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi
    constructor
    · rintro ⟨h₀,h₁⟩
      exact ⟨(gc J.lo _).mp h₀ |>.trans (contract_extend I.lo I.lo_sat).le,
        (gc I.hi _).mp h₁ |>.trans (contract_extend J.hi J.hi_sat).le⟩
    · exact fun h => ⟨gc.monotone_l h.1, gc.monotone_l h.2⟩

def rationalOverEquivalence (P : QuillenFreeZ) : Over P ≌ RationalLayer P :=
  (overEquivalence P).trans (rationalOrderIso P).equivalence

#print axioms rationalOrderIso
#print axioms rationalOverEquivalence
end IntegralLayer
end
end K124.QuillenFreeZ
