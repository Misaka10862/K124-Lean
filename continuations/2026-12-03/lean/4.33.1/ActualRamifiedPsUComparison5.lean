import ActualEisensteinModulus
import ActualResidueCharacterNormalization5
import ActualRawBorelComparison5
import Development.AutomorphicSpectrum.Proofs.BlockDecomposition.InductionReindexEquiv

/-! Stage 5 local normalization comparison. These are the original Stage 4
public comparison declarations, separated from the same-cusp source graph.
The CM-place equality is the definitional expansion of the original `cPl`.
The additional endpoint constructs a concrete original-`psU` full-lattice
vector from the original raw vector theorem. -/

noncomputable section

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain Matrix Formalism.UG
open GlobalTheory.PRep GlobalTheory.LGrp GlobalTheory.SmGL
open RankThreeHaar

section Completion

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (w : HeightOneSpectrum (𝓞 E)) (hw : GlobalTheory.CuspRep.conjSrc (IsCMField.complexConj E).toRingEquiv w = w)
variable (z : ℂˣ)

set_option quotPrecheck false

local notation "Lw" => w.adicCompletion E
local notation "σw" => cmConjAtFixedCompletion w hw
local notation "Braw" => upperTriangularUnitary σw 3
local notation "B" => borelU σw 3
local notation "τraw" => ofChar ((residueScaledFirstCharacter w z).comp
  (unitaryBorelDiagonal (σ := σw) (n := 3) 0))
local notation "τnorm" => charRep
  ((unrU Lw (n := 3) (fun _ : Fin 1 => z)).comp (torusU σw 3).subtype)

local instance comparisonUnitaryLocallyCompact : LocallyCompactSpace (GU σw 3) :=
  locallyCompact_GU σw (cmConjAtFixedCompletion_continuous w hw) 3

/-- Exact equality of the actual inducing representations, with the
original positive modulus and the original Levi projection. -/
theorem completed_inducingRepresentation (b : Braw) :
    GlobalTheory.LGrp.twist (B).deltaHalf ((τnorm).comp (B).p)
      (upperTriangularUnitaryBorelEquiv σw 3 b) = τraw b := by
  apply LinearMap.ext
  intro c
  change ((B).deltaHalf (upperTriangularUnitaryBorelEquiv σw 3 b) : ℂ) *
      ((unrU Lw (n := 3) (fun _ : Fin 1 => z)
        ((B).p (upperTriangularUnitaryBorelEquiv σw 3 b)).val : ℂ) * c) =
    (residueScaledFirstCharacter w z (unitaryBorelDiagonal 0 b) : ℂ) * c
  rw [rankThree_borelU_unrU_apply,
    completed_borelU_deltaHalf w hw,
    borelU_p_upperTriangular_diagonal,
    residueScaledFirstCharacter_eq_absPow_mul w z]
  simp only [MonoidHom.mul_apply, Units.val_mul]
  exact (mul_assoc _ _ _).symm

/-- An actual equivalence of representations.  Both source and target are
the existing smooth induced models, and the target is literally `psU`. -/
def completed_rawToPsU :
    (smInd Braw τraw).Equiv (psU σw (n := 3) (fun _ : Fin 1 => z)) := by
  let e : smoothPart (ind Braw τraw) ≃ₗ[ℂ] (B).IndSpace τnorm :=
    GlobalTheory.CompanionTheory.ParIndReindex.indEquiv
      (MulEquiv.refl (GU σw 3)) continuous_id continuous_id
      (H := Braw) (H' := (B).Q)
      (fun g => (mem_borelU_Q σw 3 g).symm)
      (σ := τraw)
      (σ' := GlobalTheory.LGrp.twist (B).deltaHalf ((τnorm).comp (B).p))
      (fun b => completed_inducingRepresentation w hw z b)
  refine Representation.Equiv.mk e ?_
  intro g
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- The comparison preserves the underlying function, not merely its
isomorphism class or its fixed-vector dimension. -/
@[simp] theorem completed_rawToPsU_apply
    (f : smoothPart (ind Braw τraw)) (g : GU σw 3) :
    (completed_rawToPsU w hw z f).val.val g = f.val.val g := rfl

theorem completed_rawToPsU_intertwines
    (f : smoothPart (ind Braw τraw)) (g : GU σw 3) :
    completed_rawToPsU w hw z (smInd Braw τraw g f) =
      psU σw (n := 3) (fun _ : Fin 1 => z) g (completed_rawToPsU w hw z f) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (completed_rawToPsU w hw z).toIntertwiningMap g f

theorem completed_rawToPsU_injective : Function.Injective (completed_rawToPsU w hw z) :=
  (completed_rawToPsU w hw z).toLinearEquiv.injective

theorem completed_rawToPsU_at_one
    (f : smoothPart (ind Braw τraw)) (hf : f.val.val 1 = 1) :
    (completed_rawToPsU w hw z f).val.val 1 = 1 := hf

theorem completed_rawToPsU_ne_zero
    (f : smoothPart (ind Braw τraw)) (hf : f.val.val 1 = 1) :
    completed_rawToPsU w hw z f ≠ 0 := by
  intro h
  have hv := congrArg (fun v : (B).IndSpace τnorm => v.val.val 1) h
  change f.val.val 1 = 0 at hv
  rw [hf] at hv
  exact one_ne_zero hv

/-- Every existing pointwise level identity survives unchanged.  This is
used below on the actual standard frame and full lattice from Stage 3. -/
theorem completed_rawToPsU_right_fixed
    (f : smoothPart (ind Braw τraw)) (K : Subgroup (GU σw 3))
    (hf : ∀ k ∈ K, ∀ g : GU σw 3, f.val.val (g * k) = f.val.val g) :
    ∀ k ∈ K, psU σw (n := 3) (fun _ : Fin 1 => z) k
      (completed_rawToPsU w hw z f) = completed_rawToPsU w hw z f := by
  intro k hk
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact hf k hk g


/-- An actual full-lattice vector in the original normalized principal series
of the same completed unitary group. The raw vector is the original proved
`bumpInd` construction; no invariant-vector or comparison hypothesis is added.
This statement is local and does not assert packet membership or occurrence. -/
theorem completed_psUFullLatticeVector5 :
    ∃ f : (B).IndSpace τnorm,
      f.val.val 1 = 1 ∧ f ≠ 0 ∧
      ∀ k ∈ KU σw 3,
        psU σw (n := 3) (fun _ : Fin 1 => z) k f = f := by
  obtain ⟨f, hf, h1, hK⟩ := rankThreePrincipalSeriesHasFullLatticeFixed σw
    (valued_cmConjAtFixedCompletion w hw) (residueScaledFirstCharacter w z)
    (residueScaledFirstCharacter_unramified w z)
  exact ⟨completed_rawToPsU w hw z ⟨f, hf⟩, h1,
    completed_rawToPsU_ne_zero w hw z ⟨f, hf⟩ h1,
    completed_rawToPsU_right_fixed w hw z ⟨f, hf⟩ (KU σw 3) hK⟩

end Completion

#print axioms completed_inducingRepresentation
#print axioms completed_rawToPsU
#print axioms completed_rawToPsU_intertwines
#print axioms completed_rawToPsU_ne_zero
#print axioms completed_psUFullLatticeVector5

end K124.UnitaryNeighbors
