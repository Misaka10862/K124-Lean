import ActualRankThreeUnipotentCoordinates
import ActualRankThreeHaarScalars

/-!
# Original unitary Borel modulus from its actual coordinates

This module has no Stage 3 or global automorphic imports.  Its group,
unipotent radical, torus, conjugation, modulus and positive half modulus
are the original `GlobalTheory.LGrp.borelU` objects.  The topological
field hypotheses are instantiated on the actual fixed CM completions in
`ActualEisensteinModulus`; this file alone is not an actual-place or
automorphic-occurrence conclusion.
-/

noncomputable section

namespace K124.UnitaryNeighbors.RankThreeHaar

open Matrix Formalism.UG GlobalTheory.LGrp MeasureTheory Topology
open scoped NNReal ENNReal

variable {L : Type} [Field L]
  [Valued L (WithZero (Multiplicative ℤ))] [CharZero L]
  [LocallyCompactSpace L] [SecondCountableTopology L]

variable (σ : L →+* L) (hσ : Function.Involutive σ) (hσc : Continuous σ)
variable (δ : L) (hδ0 : δ ≠ 0) (hδ : σ δ = -δ)
variable (hσχ : ∀ a : Lˣ,
  distribHaarChar L (Units.map σ.toMonoidHom a) = distribHaarChar L a)

local instance coefficientMeasurable : MeasurableSpace L := borel L
local instance coefficientBorel : BorelSpace L := ⟨rfl⟩

local instance matrixSecondCountable :
    SecondCountableTopology (Matrix (Fin 3) (Fin 3) L) :=
  inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → L))

local instance oppositeMatrixSecondCountable :
    SecondCountableTopology (Matrix (Fin 3) (Fin 3) L)ᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology

local instance generalLinearSecondCountable :
    SecondCountableTopology (GL (Fin 3) L) :=
  Units.isEmbedding_embedProduct.secondCountableTopology

local instance unitarySecondCountable : SecondCountableTopology (GU σ 3) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

local instance radicalSecondCountable : SecondCountableTopology (borelU σ 3).U :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

local instance radicalT2 : T2Space (borelU σ 3).U := inferInstance
local instance radicalMeasurable : MeasurableSpace (borelU σ 3).U := borel _
local instance radicalBorel : BorelSpace (borelU σ 3).U := ⟨rfl⟩

local instance skewSecondCountable : SecondCountableTopology (skew σ) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

local instance skewT2 : T2Space (skew σ) := inferInstance
local instance skewMeasurable : MeasurableSpace (skew σ) := borel _
local instance skewBorel : BorelSpace (skew σ) := ⟨rfl⟩

include hσ hσc δ hδ0 hδ hσχ

/-- The original conjugation automorphism of the original radical has
the product of the two actual Haar blocks. -/
theorem borelU_torusConjugation_haarChar (d : torusU σ 3) :
    letI : LocallyCompactSpace (GU σ 3) := locallyCompact_GU σ hσc 3
    letI : LocallyCompactSpace (borelU σ 3).U :=
      (borelU σ 3).closed_U.isClosedEmbedding_subtypeVal.locallyCompactSpace
    mulEquivHaarChar
      (conjAut (borelU σ 3).U
        ⟨(borelU σ 3).s d,
          (borelU σ 3).Q_le_normalizer ((borelU σ 3).s_mem d)⟩) =
      distribHaarChar L (d.val 0) ^ 2 := by
  letI : LocallyCompactSpace (GU σ 3) := locallyCompact_GU σ hσc 3
  letI : LocallyCompactSpace (borelU σ 3).U :=
    (borelU σ 3).closed_U.isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI : LocallyCompactSpace (skew σ) :=
    (isClosed_skew σ hσc).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let Φ := unipotentCoordinates σ hσ hσc
  let α := conjAut (borelU σ 3).U
    ⟨(borelU σ 3).s d, (borelU σ 3).Q_le_normalizer ((borelU σ 3).s_mem d)⟩
  let sA := scalarMultiplication (d.val 0 / d.val 1)
  let sC := normScale σ hσ (d.val 0)
  have hcoord : ∀ x t, α (Φ (x, t)) = Φ (sA x, sC t) := by
    intro x t
    change α (Φ (x, t)) =
      Φ (((((d.val 0 / d.val 1 : Lˣ) : L)) * x), normScale σ hσ (d.val 0) t)
    rw [Units.val_div_eq_div_val]
    exact unipotentCoordinates_conj σ hσ hσc d x t
  have hblocks := haarChar_of_twoBlock_coordinates Φ
    (unipotentCoordinates_right_translation σ hσ hσc) α sA sC hcoord
  have hb : d.val 1 * Units.map σ.toMonoidHom (d.val 1) = 1 :=
    torus_middle_normUnit_one σ d
  change mulEquivHaarChar α = _
  rw [hblocks]
  change addEquivAddHaarChar (scalarMultiplication (d.val 0 / d.val 1)) *
      addEquivAddHaarChar (normScale σ hσ (d.val 0)) = _
  rw [scalarMultiplication_haarChar,
    normScale_haarChar σ hσ hσc δ hδ0 hδ hσχ,
    firstBlock_haarChar σ hσχ (d.val 0) (d.val 1) hb]
  ring

/-- The equality is with the original `LeviDatum.delta`, whose definition
uses `u ↦ d*u*d⁻¹` and image-scaling Haar character. -/
theorem borelU_delta_from_coordinates (q : (borelU σ 3).Q) :
    letI : LocallyCompactSpace (GU σ 3) := locallyCompact_GU σ hσc 3
    (borelU σ 3).delta q =
      distribHaarChar L (((borelU σ 3).p q).val 0) ^ 2 := by
  letI : LocallyCompactSpace (GU σ 3) := locallyCompact_GU σ hσc 3
  letI : LocallyCompactSpace (borelU σ 3).U :=
    (borelU σ 3).closed_U.isClosedEmbedding_subtypeVal.locallyCompactSpace
  rw [(borelU σ 3).delta_apply]
  change mulEquivHaarChar
    (conjAut (borelU σ 3).U
      ⟨(borelU σ 3).s ((borelU σ 3).p q),
        (borelU σ 3).Q_le_normalizer
          ((borelU σ 3).s_mem ((borelU σ 3).p q))⟩) = _
  exact borelU_torusConjugation_haarChar σ hσ hσc δ hδ0 hδ hσχ
    ((borelU σ 3).p q)

/-- The positive square root in the original normalized induction equals
the positive Haar scalar of the first diagonal coordinate. -/
theorem borelU_deltaHalf_from_coordinates (q : (borelU σ 3).Q) :
    letI : LocallyCompactSpace (GU σ 3) := locallyCompact_GU σ hσc 3
    ((borelU σ 3).deltaHalf q : ℂ) =
      ((distribHaarChar L (((borelU σ 3).p q).val 0) : ℝ) : ℂ) := by
  letI : LocallyCompactSpace (GU σ 3) := locallyCompact_GU σ hσc 3
  rw [(borelU σ 3).deltaHalf_coe,
    borelU_delta_from_coordinates σ hσ hσc δ hδ0 hδ hσχ]
  change (Real.sqrt
      ((distribHaarChar L (((borelU σ 3).p q).val 0) : ℝ) ^ 2) : ℂ) = _
  rw [Real.sqrt_sq (NNReal.coe_nonneg _)]

#print axioms borelU_torusConjugation_haarChar
#print axioms borelU_delta_from_coordinates
#print axioms borelU_deltaHalf_from_coordinates

end K124.UnitaryNeighbors.RankThreeHaar
