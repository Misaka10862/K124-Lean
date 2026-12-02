import ActualRankThreeUnitaryModulus
import GroundTheory.GlobalFields.KummerTheory.LocalIndexAtPlace
import GroundTheory.LocalFields.LocalFourierHaar
import Formalism.ConjugateSelfDual.Statement

/-! Actual completion scalar normalization, split from the CM argument so
that the original residue-field normalization can be checked independently.
The original public statements use only the pinned local valuation and Haar
APIs.  Elaboration and coercion repairs are recorded in the build audit. -/
noncomputable section
namespace K124.UnitaryNeighbors.RankThreeHaar
open MeasureTheory Topology NumberField IsDedekindDomain Formalism.UG
open GlobalTheory.LGrp GlobalTheory.SmGL GlobalTheory.SplitWeil
open scoped NNReal ENNReal

section CompletionScalar

variable {E : Type} [Field E] [NumberField E]
variable (w : HeightOneSpectrum (𝓞 E))

local instance completionScalarMeasurable : MeasurableSpace (w.adicCompletion E) :=
  borel _
local instance completionScalarBorel : BorelSpace (w.adicCompletion E) := ⟨rfl⟩

/-- The original valuation logarithm equals the original local-field order.
This combines the two pinned norm formulas with injectivity of integer
powers. It does not assume a modulus formula. -/
theorem completed_ordL_eq_localOrd5 {x : w.adicCompletion E} (hx : x ≠ 0) :
    ordL x = GroundTheory.LocalField.ord x := by
  have h1 := GroundTheory.Global.norm_eq_absNorm_zpow_neg_ord w hx
  have h2 := GroundTheory.Global.normalizedAbv_eq_zpow w hx
  rw [GroundTheory.Global.normalizedAbv_apply] at h2
  have hN : (1 : ℝ) < Ideal.absNorm w.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  have hlog := zpow_right_injective₀
    (a := (Ideal.absNorm w.asIdeal : ℝ)) (by linarith) hN.ne'
    (h2.symm.trans h1)
  rw [GlobalTheory.LGrp.ordL_eq]
  exact (congrArg Neg.neg hlog).trans (neg_neg _)

/-- The existing local Haar character has exactly the extension-field residue
normalization, including at a ramified place. -/
theorem completed_distribHaarChar (a : (w.adicCompletion E)ˣ) :
    distribHaarChar (w.adicCompletion E) a =
      (Formalism.ConjugateSelfDual.normV w : ℝ≥0) ^ (-ordL (a : w.adicCompletion E)) := by
  rw [GroundTheory.LocalField.distribHaarChar_eq_modulus,
    GroundTheory.LocalField.modulus_of_ne_zero a.ne_zero,
    GroundTheory.LocalField.residueCard,
    GroundTheory.Global.natCard_residueField_adicCompletion,
    ← completed_ordL_eq_localOrd5 w a.ne_zero]
  rfl

/-- The *existing* `absPow` at exponent one is the first Haar block. -/
theorem completed_absPow_one (a : (w.adicCompletion E)ˣ) :
    (absPow (w.adicCompletion E) 1 a : ℂ) =
      (Formalism.ConjugateSelfDual.normV w : ℂ) ^ (-ordL (a : w.adicCompletion E)) := by
  rw [val_absPow, Complex.cpow_one]
  change (((distribHaarChar (w.adicCompletion E) a : ℝ≥0) : ℝ) : ℂ) = _
  rw [completed_distribHaarChar]
  rw [NNReal.coe_zpow, Complex.ofReal_zpow]
  simp only [NNReal.coe_natCast, Complex.ofReal_natCast]

/-- A character equality on the original local field. -/
theorem completed_absPow_one_eq_unrL :
    absPow (w.adicCompletion E) 1 =
      unrL (w.adicCompletion E)
        ((Units.mk0 (Formalism.ConjugateSelfDual.normV w : ℂ)
          (Nat.cast_ne_zero.mpr
            (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w)).ne'))⁻¹) := by
  apply MonoidHom.ext
  intro a
  apply Units.ext
  rw [completed_absPow_one, unrL_apply]
  simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
    inv_zpow, zpow_neg]

theorem completed_distribHaarChar_unit (a : (w.adicCompletion E)ˣ)
    (ha : Valued.v (a : w.adicCompletion E) = 1) :
    distribHaarChar (w.adicCompletion E) a = 1 := by
  rw [completed_distribHaarChar, GlobalTheory.LGrp.ordL_eq, ha]
  simp

theorem completed_distribHaarChar_uniformizer (a : (w.adicCompletion E)ˣ)
    (ha : ordL (a : w.adicCompletion E) = 1) :
    distribHaarChar (w.adicCompletion E) a =
      (Formalism.ConjugateSelfDual.normV w : ℝ≥0)⁻¹ := by
  rw [completed_distribHaarChar, ha]
  simp

end CompletionScalar

#print axioms completed_ordL_eq_localOrd5
#print axioms completed_distribHaarChar
#print axioms completed_absPow_one_eq_unrL
end K124.UnitaryNeighbors.RankThreeHaar
