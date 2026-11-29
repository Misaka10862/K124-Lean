import GaussianParabolicGeneration

namespace K124

open ModularGroup CongruenceSubgroup
open scoped Matrix MatrixGroups

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def gaussianEightCusps : Fin 4 → SL(2, ℤ) :=
  ![⟨!![1, 0; 0, 1], by decide⟩, ⟨!![0, -1; 1, 0], by decide⟩, ⟨!![1, 0; 2, 1], by decide⟩, ⟨!![1, 0; 4, 1], by decide⟩]

def gaussianEightWidths : Fin 4 → ℕ := ![1, 8, 2, 1]

def gaussianEightParabolics (i : Fin 4) : SL(2, ℤ) :=
  gaussianEightCusps i * T ^ (gaussianEightWidths i : ℤ) * (gaussianEightCusps i)⁻¹

def gaussianEightCosets : Fin 12 → SL(2, ℤ) :=
  ![⟨!![1, 0; 0, 1], by decide⟩, ⟨!![1, 0; -2, 1], by decide⟩, ⟨!![1, 0; 2, 1], by decide⟩, ⟨!![1, 0; 4, 1], by decide⟩, ⟨!![0, -1; 1, -3], by decide⟩, ⟨!![0, -1; 1, -2], by decide⟩, ⟨!![0, -1; 1, -1], by decide⟩, ⟨!![0, -1; 1, 0], by decide⟩, ⟨!![0, -1; 1, 1], by decide⟩, ⟨!![0, -1; 1, 2], by decide⟩, ⟨!![0, -1; 1, 3], by decide⟩, ⟨!![0, -1; 1, 4], by decide⟩]

private def gaussianEightSMove : Fin 12 → Fin 12 := ![7, 9, 5, 11, 10, 2, 8, 0, 6, 1, 4, 3]
private def gaussianEightTMove : Fin 12 → Fin 12 := ![0, 2, 1, 3, 5, 6, 7, 8, 9, 10, 11, 4]

private def gaussianEightSWord : Fin 12 → GaussianParabolicWord 4 :=
  ![(false, []), (false, []), (false, []), (false, [(1, true)]), (false, [(2, false), (0, false)]), (true, []), (true, [(0, false)]), (true, []), (false, [(0, true)]), (true, []), (true, [(1, false), (3, false)]), (true, [(1, false)])]

private def gaussianEightTWord : Fin 12 → GaussianParabolicWord 4 :=
  ![(false, [(0, false)]), (true, [(0, true)]), (true, [(2, false), (0, false)]), (false, [(3, false)]), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, [(1, false)])]

theorem gaussianEightParabolicGeneration :
    Gamma0 8 = Subgroup.closure (insert (-1) (Set.range gaussianEightParabolics)) ∧
      ∀ a : SL(2, ℤ), ∃ i, a * (gaussianEightCosets i)⁻¹ ∈ Gamma0 8 :=
  gamma0FromParabolicTables gaussianEightParabolics gaussianEightCosets 0
    (by decide) (by decide) (by decide) (by decide) gaussianEightSMove gaussianEightTMove
    (by decide) (by decide) gaussianEightSWord gaussianEightTWord (by decide) (by decide)

def gaussianEightCuspOfCoset : Fin 12 → Fin 4 × ℕ := ![(0, 0), (2, 1), (2, 0), (3, 0), (1, 5), (1, 6), (1, 7), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4)]

theorem gaussianEightCuspCoverage : ∀ i,
    let (j, b) := gaussianEightCuspOfCoset i
    b < gaussianEightWidths j ∧
      ((gaussianEightCosets i * (gaussianEightCusps j * T ^ (b : ℤ))⁻¹) 1 0 : ZMod 8) = 0 := by
  decide

def gaussianEightEtaDivisors : Fin 4 → ℤ := ![1, 2, 4, 8]

def gaussianEightCuspFactors : Fin 4 → Fin 4 → SL(2, ℤ) :=
  ![
  ![⟨!![1, 0; 0, 1], by decide⟩, ⟨!![1, 0; 0, 1], by decide⟩, ⟨!![1, 0; 0, 1], by decide⟩, ⟨!![1, 0; 0, 1], by decide⟩],
  ![⟨!![0, -1; 1, 0], by decide⟩, ⟨!![0, -1; 1, 0], by decide⟩, ⟨!![0, -1; 1, 0], by decide⟩, ⟨!![0, -1; 1, 0], by decide⟩],
  ![⟨!![1, 0; 2, 1], by decide⟩, ⟨!![1, -1; 1, 0], by decide⟩, ⟨!![2, -1; 1, 0], by decide⟩, ⟨!![4, -1; 1, 0], by decide⟩],
  ![⟨!![1, 0; 4, 1], by decide⟩, ⟨!![1, 0; 2, 1], by decide⟩, ⟨!![1, -1; 1, 0], by decide⟩, ⟨!![2, -1; 1, 0], by decide⟩]]

def gaussianEightTriangularFactors : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![
  ![!![1, 0; 0, 1], !![2, 0; 0, 1], !![4, 0; 0, 1], !![8, 0; 0, 1]],
  ![!![1, 0; 0, 1], !![1, 0; 0, 2], !![1, 0; 0, 4], !![1, 0; 0, 8]],
  ![!![1, 0; 0, 1], !![2, 1; 0, 1], !![2, 1; 0, 2], !![2, 1; 0, 4]],
  ![!![1, 0; 0, 1], !![2, 0; 0, 1], !![4, 1; 0, 1], !![4, 1; 0, 2]]]

def gaussianEightCuspFrequencies : Fin 4 → Fin 4 → ℤ :=
  ![
  ![1, 2, 4, 8],
  ![8, 4, 2, 1],
  ![2, 4, 2, 1],
  ![1, 2, 4, 2]]

theorem gaussianEightCuspFactorizations : ∀ i j,
    let D : Matrix (Fin 2) (Fin 2) ℤ := !![gaussianEightEtaDivisors j, 0; 0, 1]
    let U := gaussianEightTriangularFactors i j
    (gaussianEightCuspFactors i j : Matrix (Fin 2) (Fin 2) ℤ) * U =
      D * (gaussianEightCusps i : Matrix (Fin 2) (Fin 2) ℤ) ∧
      0 < U 0 0 ∧ U 1 0 = 0 ∧ 0 < U 1 1 ∧
      gaussianEightCuspFrequencies i j * U 1 1 = (gaussianEightWidths i : ℤ) * U 0 0 := by
  decide

#print axioms gaussianEightParabolicGeneration
#print axioms gaussianEightCuspCoverage
#print axioms gaussianEightCuspFactorizations

def gaussianSixteenCusps : Fin 6 → SL(2, ℤ) :=
  ![⟨!![1, 0; 0, 1], by decide⟩, ⟨!![0, -1; 1, 0], by decide⟩, ⟨!![1, 0; 2, 1], by decide⟩, ⟨!![1, 0; 4, 1], by decide⟩, ⟨!![1, 0; -4, 1], by decide⟩, ⟨!![1, 0; 8, 1], by decide⟩]

def gaussianSixteenWidths : Fin 6 → ℕ := ![1, 16, 4, 1, 1, 1]

def gaussianSixteenParabolics (i : Fin 6) : SL(2, ℤ) :=
  gaussianSixteenCusps i * T ^ (gaussianSixteenWidths i : ℤ) * (gaussianSixteenCusps i)⁻¹

def gaussianSixteenCosets : Fin 24 → SL(2, ℤ) :=
  ![⟨!![1, 0; 0, 1], by decide⟩, ⟨!![1, 0; -6, 1], by decide⟩, ⟨!![1, 0; -4, 1], by decide⟩, ⟨!![1, 0; -2, 1], by decide⟩, ⟨!![1, 0; 2, 1], by decide⟩, ⟨!![1, 0; 4, 1], by decide⟩, ⟨!![1, 0; 6, 1], by decide⟩, ⟨!![1, 0; 8, 1], by decide⟩, ⟨!![0, -1; 1, -7], by decide⟩, ⟨!![0, -1; 1, -6], by decide⟩, ⟨!![0, -1; 1, -5], by decide⟩, ⟨!![0, -1; 1, -4], by decide⟩, ⟨!![0, -1; 1, -3], by decide⟩, ⟨!![0, -1; 1, -2], by decide⟩, ⟨!![0, -1; 1, -1], by decide⟩, ⟨!![0, -1; 1, 0], by decide⟩, ⟨!![0, -1; 1, 1], by decide⟩, ⟨!![0, -1; 1, 2], by decide⟩, ⟨!![0, -1; 1, 3], by decide⟩, ⟨!![0, -1; 1, 4], by decide⟩, ⟨!![0, -1; 1, 5], by decide⟩, ⟨!![0, -1; 1, 6], by decide⟩, ⟨!![0, -1; 1, 7], by decide⟩, ⟨!![0, -1; 1, 8], by decide⟩]

private def gaussianSixteenSMove : Fin 24 → Fin 24 := ![15, 21, 19, 17, 13, 11, 9, 23, 22, 6, 12, 5, 10, 4, 16, 0, 14, 3, 20, 2, 18, 1, 8, 7]
private def gaussianSixteenTMove : Fin 24 → Fin 24 := ![0, 3, 2, 4, 6, 5, 1, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 8]

private def gaussianSixteenSWord : Fin 24 → GaussianParabolicWord 6 :=
  ![(false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, [(1, true)]), (false, [(5, true), (1, true)]), (true, []), (true, [(3, false)]), (true, []), (false, [(3, true)]), (true, []), (true, [(0, false)]), (true, []), (false, [(0, true)]), (true, []), (true, [(4, false)]), (true, []), (false, [(4, true)]), (true, []), (true, [(1, false), (5, false)]), (true, [(1, false)])]

private def gaussianSixteenTWord : Fin 24 → GaussianParabolicWord 6 :=
  ![(false, [(0, false)]), (true, [(4, true)]), (false, [(4, false)]), (true, [(0, true)]), (true, [(3, true)]), (false, [(3, false)]), (true, [(5, true), (1, true)]), (false, [(5, false)]), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, []), (false, [(1, false)])]

theorem gaussianSixteenParabolicGeneration :
    Gamma0 16 = Subgroup.closure (insert (-1) (Set.range gaussianSixteenParabolics)) ∧
      ∀ a : SL(2, ℤ), ∃ i, a * (gaussianSixteenCosets i)⁻¹ ∈ Gamma0 16 :=
  gamma0FromParabolicTables gaussianSixteenParabolics gaussianSixteenCosets 0
    (by decide) (by decide) (by decide) (by decide) gaussianSixteenSMove gaussianSixteenTMove
    (by decide) (by decide) gaussianSixteenSWord gaussianSixteenTWord (by decide) (by decide)

def gaussianSixteenCuspOfCoset : Fin 24 → Fin 6 × ℕ := ![(0, 0), (2, 2), (4, 0), (2, 3), (2, 0), (3, 0), (2, 1), (5, 0), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)]

theorem gaussianSixteenCuspCoverage : ∀ i,
    let (j, b) := gaussianSixteenCuspOfCoset i
    b < gaussianSixteenWidths j ∧
      ((gaussianSixteenCosets i * (gaussianSixteenCusps j * T ^ (b : ℤ))⁻¹) 1 0 : ZMod 16) = 0 := by
  decide

def gaussianSixteenEtaDivisors : Fin 5 → ℤ := ![1, 2, 4, 8, 16]

def gaussianSixteenCuspFactors : Fin 6 → Fin 5 → SL(2, ℤ) :=
  ![
  ![⟨!![1, 0; 0, 1], by decide⟩, ⟨!![1, 0; 0, 1], by decide⟩, ⟨!![1, 0; 0, 1], by decide⟩, ⟨!![1, 0; 0, 1], by decide⟩, ⟨!![1, 0; 0, 1], by decide⟩],
  ![⟨!![0, -1; 1, 0], by decide⟩, ⟨!![0, -1; 1, 0], by decide⟩, ⟨!![0, -1; 1, 0], by decide⟩, ⟨!![0, -1; 1, 0], by decide⟩, ⟨!![0, -1; 1, 0], by decide⟩],
  ![⟨!![1, 0; 2, 1], by decide⟩, ⟨!![1, -1; 1, 0], by decide⟩, ⟨!![2, -1; 1, 0], by decide⟩, ⟨!![4, -1; 1, 0], by decide⟩, ⟨!![8, -1; 1, 0], by decide⟩],
  ![⟨!![1, 0; 4, 1], by decide⟩, ⟨!![1, 0; 2, 1], by decide⟩, ⟨!![1, -1; 1, 0], by decide⟩, ⟨!![2, -1; 1, 0], by decide⟩, ⟨!![4, -1; 1, 0], by decide⟩],
  ![⟨!![1, 0; -4, 1], by decide⟩, ⟨!![1, 0; -2, 1], by decide⟩, ⟨!![1, 1; -1, 0], by decide⟩, ⟨!![2, 1; -1, 0], by decide⟩, ⟨!![4, 1; -1, 0], by decide⟩],
  ![⟨!![1, 0; 8, 1], by decide⟩, ⟨!![1, 0; 4, 1], by decide⟩, ⟨!![1, 0; 2, 1], by decide⟩, ⟨!![1, -1; 1, 0], by decide⟩, ⟨!![2, -1; 1, 0], by decide⟩]]

def gaussianSixteenTriangularFactors : Fin 6 → Fin 5 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![
  ![!![1, 0; 0, 1], !![2, 0; 0, 1], !![4, 0; 0, 1], !![8, 0; 0, 1], !![16, 0; 0, 1]],
  ![!![1, 0; 0, 1], !![1, 0; 0, 2], !![1, 0; 0, 4], !![1, 0; 0, 8], !![1, 0; 0, 16]],
  ![!![1, 0; 0, 1], !![2, 1; 0, 1], !![2, 1; 0, 2], !![2, 1; 0, 4], !![2, 1; 0, 8]],
  ![!![1, 0; 0, 1], !![2, 0; 0, 1], !![4, 1; 0, 1], !![4, 1; 0, 2], !![4, 1; 0, 4]],
  ![!![1, 0; 0, 1], !![2, 0; 0, 1], !![4, -1; 0, 1], !![4, -1; 0, 2], !![4, -1; 0, 4]],
  ![!![1, 0; 0, 1], !![2, 0; 0, 1], !![4, 0; 0, 1], !![8, 1; 0, 1], !![8, 1; 0, 2]]]

def gaussianSixteenCuspFrequencies : Fin 6 → Fin 5 → ℤ :=
  ![
  ![1, 2, 4, 8, 16],
  ![16, 8, 4, 2, 1],
  ![4, 8, 4, 2, 1],
  ![1, 2, 4, 2, 1],
  ![1, 2, 4, 2, 1],
  ![1, 2, 4, 8, 4]]

theorem gaussianSixteenCuspFactorizations : ∀ i j,
    let D : Matrix (Fin 2) (Fin 2) ℤ := !![gaussianSixteenEtaDivisors j, 0; 0, 1]
    let U := gaussianSixteenTriangularFactors i j
    (gaussianSixteenCuspFactors i j : Matrix (Fin 2) (Fin 2) ℤ) * U =
      D * (gaussianSixteenCusps i : Matrix (Fin 2) (Fin 2) ℤ) ∧
      0 < U 0 0 ∧ U 1 0 = 0 ∧ 0 < U 1 1 ∧
      gaussianSixteenCuspFrequencies i j * U 1 1 = (gaussianSixteenWidths i : ℤ) * U 0 0 := by
  decide

#print axioms gaussianSixteenParabolicGeneration
#print axioms gaussianSixteenCuspCoverage
#print axioms gaussianSixteenCuspFactorizations

end K124
