import ActualRankThreeUnitaryModulus
import ActualEisensteinHaarNormalization

/-!
# The original unitary `deltaHalf` at the actual ramified completion

This file computes `GlobalTheory.LGrp.borelU.deltaHalf` itself.  Its measure
convention is the image-scaling convention from the pinned `modulus_measure`:
conjugation is `u ↦ d * u * d⁻¹`.  Translation plus shear makes product Haar
measure invariant in the actual coordinates; both conjugation blocks have
Haar character `|a|_E`.  Hence the original modulus is `|a|_E ^ 2`, and its
positive half is `|a|_E`.

The proof uses field coordinates, so it does not assume that `1/2` is
integral.  The Eisenstein specialization separately identifies the actual
residue cardinality as three.
-/

noncomputable section

namespace K124.UnitaryNeighbors.RankThreeHaar

open NumberField IsDedekindDomain MeasureTheory Topology
open Formalism.UG GlobalTheory.LGrp GlobalTheory.SmGL GlobalTheory.SplitWeil
open scoped NNReal ENNReal



section ActualCompletion

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (w : HeightOneSpectrum (𝓞 E)) (hw : GlobalTheory.CuspRep.conjSrc (IsCMField.complexConj E).toRingEquiv w = w)

local notation "Lw" => w.adicCompletion E
local notation "σw" => cmConjAtFixedCompletion w hw

local instance completedCoefficientMeasurable : MeasurableSpace Lw := borel Lw
local instance completedCoefficientBorel : BorelSpace Lw := ⟨rfl⟩

local instance completedUnitaryLocallyCompact : LocallyCompactSpace (GU σw 3) :=
  GlobalTheory.LGrp.locallyCompact_GU σw (cmConjAtFixedCompletion_continuous w hw) 3

local instance completedUnipotentLocallyCompact :
    LocallyCompactSpace (borelU σw 3).U :=
  (borelU σw 3).closed_U.isClosedEmbedding_subtypeVal.locallyCompactSpace

local instance completedSkewLocallyCompact : LocallyCompactSpace (skew σw) :=
  (isClosed_skew σw (cmConjAtFixedCompletion_continuous w hw)).isClosedEmbedding_subtypeVal.locallyCompactSpace

local instance completedRadicalMeasurable : MeasurableSpace (borelU σw 3).U := borel _
local instance completedRadicalBorel : BorelSpace (borelU σw 3).U := ⟨rfl⟩

/-- The original conjugation automorphism, on the original radical, has the
product of the two actual local Haar scalars. -/
theorem completed_torusConj_haarChar (d : torusU σw 3) :
    mulEquivHaarChar
      (conjAut (borelU σw 3).U
        ⟨(borelU σw 3).s d,
          (borelU σw 3).Q_le_normalizer ((borelU σw 3).s_mem d)⟩) =
      distribHaarChar Lw (d.val 0) ^ 2 := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_completed_skew_ne_zero w hw
  exact borelU_torusConjugation_haarChar σw
    (cmConjAtFixedCompletion_involutive w hw) (cmConjAtFixedCompletion_continuous w hw)
    δ hδ0 hδ (completed_distribHaarChar_conjugation w hw) d

/-- No `delta` hypothesis is supplied: this is an equality with the original
definition evaluated on the actual completed unitary Borel. -/
theorem completed_borelU_delta (q : (borelU σw 3).Q) :
    (borelU σw 3).delta q =
      distribHaarChar Lw (((borelU σw 3).p q).val 0) ^ 2 := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_completed_skew_ne_zero w hw
  exact borelU_delta_from_coordinates σw
    (cmConjAtFixedCompletion_involutive w hw) (cmConjAtFixedCompletion_continuous w hw)
    δ hδ0 hδ (completed_distribHaarChar_conjugation w hw) q

/-- The positive square root in the original normalized induction is the
original local absolute-value character at exponent one. -/
theorem completed_borelU_deltaHalf (q : (borelU σw 3).Q) :
    (borelU σw 3).deltaHalf q =
      absPow Lw 1 (((borelU σw 3).p q).val 0) := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_completed_skew_ne_zero w hw
  apply Units.ext
  rw [val_absPow, Complex.cpow_one]
  exact borelU_deltaHalf_from_coordinates σw
    (cmConjAtFixedCompletion_involutive w hw) (cmConjAtFixedCompletion_continuous w hw)
    δ hδ0 hδ (completed_distribHaarChar_conjugation w hw) q

/-- The precise comparison required by the Stage 3 residue-scaled
character, at the original `borelU.deltaHalf` type. -/
theorem completed_borelU_deltaHalf_eq_unrL (q : (borelU σw 3).Q) :
    (borelU σw 3).deltaHalf q =
      unrL Lw
        ((Units.mk0 (Formalism.ConjugateSelfDual.normV w : ℂ)
          (Nat.cast_ne_zero.mpr
            (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w)).ne'))⁻¹)
        (((borelU σw 3).p q).val 0) := by
  rw [completed_borelU_deltaHalf w hw q, completed_absPow_one_eq_unrL]

end ActualCompletion

section Eisenstein

open UpperTheory.V

variable (w : HeightOneSpectrum (𝓞 (Kstar 3)))
variable [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]

local notation "L3" => w.adicCompletion (Kstar 3)
local notation "σ3" => cmConjAtFixedCompletion w (eisensteinRamifiedConjugationFixed62 w)

local instance eisensteinUnitaryLocallyCompact : LocallyCompactSpace (GU σ3 3) :=
  GlobalTheory.LGrp.locallyCompact_GU σ3
    (cmConjAtFixedCompletion_continuous w (eisensteinRamifiedConjugationFixed62 w)) 3

/-- The actual Eisenstein ramified half modulus, in complex scalars. -/
theorem eisensteinRamified_deltaHalf (q : (borelU σ3 3).Q) :
    ((borelU σ3 3).deltaHalf q : ℂ) =
      (3 : ℂ) ^ (-ordL ((((borelU σ3 3).p q).val 0) : L3)) := by
  rw [completed_borelU_deltaHalf w (eisensteinRamifiedConjugationFixed62 w) q,
    completed_absPow_one, eisensteinRamified_residueCard]
  norm_num

/-- Uniformizer contraction has image factor `1/9`, in the original
modulus convention; the positive half is `1/3`. -/
theorem eisensteinRamified_delta_uniformizer (q : (borelU σ3 3).Q)
    (hq : ordL ((((borelU σ3 3).p q).val 0) : L3) = 1) :
    (borelU σ3 3).delta q = (9 : ℝ≥0)⁻¹ ∧
      ((borelU σ3 3).deltaHalf q : ℂ) = (3 : ℂ)⁻¹ := by
  constructor
  · rw [completed_borelU_delta w (eisensteinRamifiedConjugationFixed62 w) q,
      eisensteinRamified_firstBlock_uniformizer w _ hq]
    norm_num
  · rw [eisensteinRamified_deltaHalf w q, hq]
    norm_num

theorem eisensteinRamified_deltaHalf_unit (q : (borelU σ3 3).Q)
    (hq : Valued.v ((((borelU σ3 3).p q).val 0) : L3) = 1) :
    (borelU σ3 3).deltaHalf q = 1 := by
  apply Units.ext
  rw [eisensteinRamified_deltaHalf w q, GlobalTheory.LGrp.ordL_eq, hq]
  simp

end Eisenstein

#print axioms completed_torusConj_haarChar
#print axioms completed_borelU_delta
#print axioms completed_borelU_deltaHalf
#print axioms completed_borelU_deltaHalf_eq_unrL
#print axioms eisensteinRamified_deltaHalf
#print axioms eisensteinRamified_delta_uniformizer

end K124.UnitaryNeighbors.RankThreeHaar
