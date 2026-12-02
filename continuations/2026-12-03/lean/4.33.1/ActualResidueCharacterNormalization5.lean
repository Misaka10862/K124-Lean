import ActualEisensteinHaarNormalization
import ActualLocalTorusCharacters5

noncomputable section
namespace K124.UnitaryNeighbors.RankThreeHaar
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.LGrp GlobalTheory.SmGL
variable {E : Type} [Field E] [NumberField E]
variable (w : HeightOneSpectrum (𝓞 E))

/-- This connects the actual Haar character to the Stage 3 character used by
the actual full-lattice vector. -/
theorem residueScaledFirstCharacter_eq_absPow_mul (z : ℂˣ) :
    K124.UnitaryNeighbors.residueScaledFirstCharacter w z =
      absPow (w.adicCompletion E) 1 * unrL (w.adicCompletion E) z := by
  rw [completed_absPow_one_eq_unrL]
  apply MonoidHom.ext
  intro a
  simp only [K124.UnitaryNeighbors.residueScaledFirstCharacter,
    MonoidHom.mul_apply, unrL_apply, mul_zpow]
  exact mul_comm _ _

#print axioms residueScaledFirstCharacter_eq_absPow_mul
end K124.UnitaryNeighbors.RankThreeHaar
