import ActualRamifiedPsUComparison5
import ActualIrreducibleFixedSubquotient5

/-!
# Actual ramified irreducible constituents of the original `psU`

The already constructed full-`KU` vector is first transported by the
actual `completed_rawToPsU`.  The proved cyclic-subquotient theorem then
produces an irreducible quotient retaining a nonzero full-`KU` fixed
vector.  Smoothness follows from the original subquotient-smoothness
theorem.  The output is the original `InUPSU` / `HasSatakeU` for any local parameter
`z` at the specified completion. The retained same-`P.cusp` assertions are
provided only by the separate compatibility wrapper.

This constructs a local smooth irreducible principal-series member.  It
does not identify a ramified LLC packet or produce a global automorphic
occurrence.  No such predicate is added as an input or as a new interface.

Fixed upstream commit: 7cbf7a0c32fca1badf05931879a37c3f8a2b03b4.
Stage 5 local extraction; actual compilation status is recorded separately.
The same-cusp wrapper retains the original public theorem names.
-/

noncomputable section

set_option quotPrecheck false

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain Matrix Formalism.UG
open GlobalTheory.PRep GlobalTheory.LGrp GlobalTheory.SmGL




section Completion

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (w : HeightOneSpectrum (𝓞 E)) (hw : GlobalTheory.CuspRep.conjSrc (IsCMField.complexConj E).toRingEquiv w = w)
variable (z : ℂˣ)

local notation "Lw" => w.adicCompletion E
local notation "σw" => cmConjAtFixedCompletion w hw
local notation "B" => borelU σw 3
local notation "τnorm" => charRep
  ((unrU Lw (n := 3) (fun _ : Fin 1 => z)).comp (torusU σw 3).subtype)

local instance constituentUnitaryLocallyCompact : LocallyCompactSpace (GU σw 3) :=
  locallyCompact_GU σw (cmConjAtFixedCompletion_continuous w hw) 3

/-- Instantiate the original full-lattice construction with the same
residue-scaled character, and use the proved normalization equivalence.
The source construction supplies the normalization `f(1) = 1`. -/
theorem completed_psUFullLatticeVector :
    ∃ f : (B).IndSpace τnorm,
      f.val.val 1 = 1 ∧ f ≠ 0 ∧
      ∀ k ∈ KU σw 3, psU σw (n := 3) (fun _ : Fin 1 => z) k f = f := completed_psUFullLatticeVector5 w hw z

/-- An actual smooth irreducible subquotient, with a retained nonzero
full-lattice fixed vector, in the original normalized principal series.
Neither an irreducibility hypothesis nor a packet-membership assumption
is introduced. -/
theorem completed_psUHasSatakeConstituent :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y)
      (τ : Representation ℂ (GU σw 3) Y) (y : Y),
      HasSatakeU τ (fun _ : Fin 1 => z) ∧
      y ≠ 0 ∧ ∀ k ∈ KU σw 3, τ k y = y := by
  obtain ⟨f, _, hf, hfK⟩ := completed_psUFullLatticeVector w hw z
  obtain ⟨Y, _, _, τ, y, hτ, hSub, hy, hyK⟩ :=
    actualIrreducibleFixedSubquotient (psU σw (n := 3) (fun _ : Fin 1 => z))
      ((B).nInd_isSmooth τnorm) (KU σw 3) f hf hfK
  have hSpherical : GlobalTheory.LGrp.IsSpherical τ (KU σw 3) := by
    intro hBot
    have hyMem : y ∈ fixed τ (KU σw 3) := GlobalTheory.LGrp.mem_fixed.2 hyK
    rw [hBot, Submodule.mem_bot] at hyMem
    exact hy hyMem
  exact ⟨Y, inferInstance, inferInstance, τ, y, ⟨⟨hτ, hSub⟩, hSpherical⟩, hy, hyK⟩

end Completion

#print axioms actualIrreducibleFixedSubquotient
#print axioms completed_psUFullLatticeVector
#print axioms completed_psUHasSatakeConstituent

end K124.UnitaryNeighbors
