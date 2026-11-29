import EtaCuspFormOfAtlas
import GaussianModularGroupTables
import Mathlib.Tactic.FinCases

namespace K124

open CongruenceSubgroup ModularGroup
open scoped Matrix MatrixGroups

private def cuspFactorOfUpperMatrix (α β : SL(2, ℤ)) (δ : ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℤ) (hg : 0 < U 0 0) (h₀ : U 1 0 = 0) (hh : 0 < U 1 1)
    (he : (β : Matrix (Fin 2) (Fin 2) ℤ) * U =
      (!![δ, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * (α : Matrix (Fin 2) (Fin 2) ℤ)) :
    EtaCuspFactor α δ where
  beta := β
  g := U 0 0
  x := U 0 1
  h := U 1 1
  g_pos := hg
  h_pos := hh
  factorization := by
    rw [← he]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact h₀
    · rfl

private def eightFactor (i j : Fin 4) : EtaCuspFactor (gaussianEightCusps i) (gaussianEightEtaDivisors j) :=
  let h := gaussianEightCuspFactorizations i j
  cuspFactorOfUpperMatrix (gaussianEightCusps i) (gaussianEightCuspFactors i j) _
    (gaussianEightTriangularFactors i j) h.2.1 h.2.2.1 h.2.2.2.1 h.1

private def sixteenFactor (i : Fin 6) (j : Fin 5) :
    EtaCuspFactor (gaussianSixteenCusps i) (gaussianSixteenEtaDivisors j) :=
  let h := gaussianSixteenCuspFactorizations i j
  cuspFactorOfUpperMatrix (gaussianSixteenCusps i) (gaussianSixteenCuspFactors i j) _
    (gaussianSixteenTriangularFactors i j) h.2.1 h.2.2.1 h.2.2.2.1 h.1

def gaussianEightEtaAtlas : EtaCuspAtlas 8 4 4 where
  representatives := gaussianEightCusps
  widths := gaussianEightWidths
  widths_pos := by decide
  divisors := gaussianEightEtaDivisors
  divisors_pos := by decide
  factors := eightFactor
  frequency := fun i j => (gaussianEightCuspFrequencies i j).toNat
  frequency_pos := by decide
  frequency_identity := by decide
  covers := by
    refine atlasCoverOfRightCosets _ _ gaussianEightParabolicGeneration.2 fun i => ?_
    rcases hi : gaussianEightCuspOfCoset i with ⟨j, b⟩
    have hb := gaussianEightCuspCoverage i
    rw [hi] at hb
    exact ⟨j, (b : ℤ), Gamma0_mem.mpr hb.2⟩
  generates := gaussianEightParabolicGeneration.1

def gaussianSixteenEtaAtlas : EtaCuspAtlas 16 6 5 where
  representatives := gaussianSixteenCusps
  widths := gaussianSixteenWidths
  widths_pos := by decide
  divisors := gaussianSixteenEtaDivisors
  divisors_pos := by decide
  factors := sixteenFactor
  frequency := fun i j => (gaussianSixteenCuspFrequencies i j).toNat
  frequency_pos := by decide
  frequency_identity := by decide
  covers := by
    refine atlasCoverOfRightCosets _ _ gaussianSixteenParabolicGeneration.2 fun i => ?_
    rcases hi : gaussianSixteenCuspOfCoset i with ⟨j, b⟩
    have hb := gaussianSixteenCuspCoverage i
    rw [hi] at hb
    exact ⟨j, (b : ℤ), Gamma0_mem.mpr hb.2⟩
  generates := gaussianSixteenParabolicGeneration.1

#print axioms gaussianEightEtaAtlas
#print axioms gaussianSixteenEtaAtlas

end K124
