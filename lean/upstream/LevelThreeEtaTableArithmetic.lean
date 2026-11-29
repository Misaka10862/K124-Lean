import EtaSeriesFiniteCertificates
import LevelThreeEtaBasis63
import LevelThreeEtaBasis125

namespace K124

open UpperHalfPlane
open scoped ModularForm

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def precision : ℕ := 200

private def unitSeriesQuotient (N : ℕ) (num den : Array ℤ) : Array ℤ :=
  (List.range (N + 1)).foldl (fun coeffs n =>
    coeffs.push (seriesEntry num n - ∑ j ∈ Finset.range n,
      seriesEntry coeffs j * seriesEntry den (n - j))) #[]

private def e1Cube := etaSeriesDenominator precision 1
private def e3Cube := etaSeriesDenominator precision 3
private def e1Ninth := etaSeriesNumerator precision 1
private def qE3Ninth := seriesProduct precision (seriesX precision) (etaSeriesNumerator precision 3)
private def b0 := unitSeriesQuotient precision e1Ninth e3Cube
private def b1 := unitSeriesQuotient precision qE3Ninth e1Cube
private def b0TimesDenominator := seriesProduct precision b0 e3Cube
private def b1TimesDenominator := seriesProduct precision b1 e1Cube

private theorem b0Certificate : ∀ n : Fin (precision + 1),
    seriesEntry b0TimesDenominator n.val = seriesEntry e1Ninth n.val := by native_decide

private theorem b1Certificate : ∀ n : Fin (precision + 1),
    seriesEntry b1TimesDenominator n.val = seriesEntry qE3Ninth n.val := by native_decide

private theorem b0Represents : RepresentsSeries precision b0 (qExpansion 1 levelThreeEta0Modular) :=
  eta0ArrayRepresents precision b0 b0Certificate

private theorem b1Represents : RepresentsSeries precision b1 (qExpansion 1 levelThreeEta1Modular) :=
  eta1ArrayRepresents precision b1 b1Certificate

private def a2 : Array ℤ := Array.ofFn fun n : Fin (precision + 1) => levelThreeEisensteinTwoCoeff n.val

private theorem a2Represents : RepresentsSeries precision a2
    (qExpansion 1 levelThreeEisensteinTwoModular) := by
  intro n hn
  rw [a2, seriesEntryOfFn _ _ (Nat.lt_succ_of_le hn), qExpansionLevelThreeEisensteinTwoCoeff]

private def alt63Column (j : Fin 20) : Array ℤ :=
  seriesProduct precision (seriesPower precision b0 (19 - j.val + 1))
    (seriesPower precision b1 (j.val + 1))

private def alt125Column (j : Fin 40) : Array ℤ :=
  seriesProduct precision (seriesProduct precision (seriesPower precision b0 (39 - j.val + 1))
    (seriesPower precision b1 (j.val + 1))) a2

private theorem alt63Represents (j : Fin 20) : RepresentsSeries precision (alt63Column j)
    (qExpansion 1 (levelThreeWeight63EtaForms j)) := by
  change RepresentsSeries precision (alt63Column j)
    (qExpansion 1 (levelThreeEtaCuspMonomial (19 - j.val) j.val))
  rw [qExpansionLevelThreeEtaCuspMonomial]
  exact seriesProductRepresents (seriesPowerRepresents b0Represents _) (seriesPowerRepresents b1Represents _)

private theorem alt125Represents (j : Fin 40) : RepresentsSeries precision (alt125Column j)
    (qExpansion 1 (levelThreeWeight125EtaForms j)) := by
  rw [qExpansionLevelThreeWeight125EtaForms]
  exact seriesProductRepresents (seriesProductRepresents
    (seriesPowerRepresents b0Represents _) (seriesPowerRepresents b1Represents _)) a2Represents

private def triangularCoordinates {d : ℕ} (basis : ℕ → Fin d → ℤ) (coeffs : Array ℤ) : Array ℤ :=
  (List.finRange d).foldl (fun acc row =>
    acc.push (seriesEntry coeffs (row.val + 1) -
      ∑ col : Fin d, basis (row.val + 1) col * seriesEntry acc col.val)) #[]

private def alt63 : Array (Array ℤ) := Array.ofFn alt63Column
private def alt125 : Array (Array ℤ) := Array.ofFn alt125Column
private def coords63 : Array (Array ℤ) :=
  alt63.map (triangularCoordinates Eisenstein63Fourier.basis)
private def coords125 : Array (Array ℤ) :=
  alt125.map (triangularCoordinates Eisenstein125Fourier.basis)

def levelThreeEta63Coordinate (i j : Fin 20) : ℤ :=
  seriesEntry (coords63[j.val]?.getD #[]) i.val

def levelThreeEta125Coordinate (i j : Fin 40) : ℤ :=
  seriesEntry (coords125[j.val]?.getD #[]) i.val

private theorem alt63Matches : ∀ (j : Fin 20) (n : Fin 101),
    seriesEntry (alt63[j.val]?.getD #[]) n.val =
      ∑ i : Fin 20, Eisenstein63Fourier.basis n.val i * levelThreeEta63Coordinate i j := by native_decide

private theorem alt125Matches : ∀ (j : Fin 40) (n : Fin 201),
    seriesEntry (alt125[j.val]?.getD #[]) n.val =
      ∑ i : Fin 40, Eisenstein125Fourier.basis n.val i * levelThreeEta125Coordinate i j := by native_decide

theorem levelThreeEta63MatchesFourierTable (j : Fin 20) (n : ℕ) (hn : n ≤ 5 * 20) :
    (qExpansion 1 (levelThreeWeight63EtaForms j)).coeff n =
      ∑ i : Fin 20, (Eisenstein63Fourier.basis n i : ℂ) * (levelThreeEta63Coordinate i j : ℂ) := by
  have hp : n ≤ precision := by unfold precision; omega
  have h := alt63Matches j ⟨n, by omega⟩
  have hAt : (alt63[j.val]?.getD #[]) = alt63Column j := by simp [alt63, j.isLt]
  rw [hAt] at h
  rw [← alt63Represents j n hp, h, Int.cast_sum]
  simp only [Int.cast_mul]

theorem levelThreeEta125MatchesFourierTable (j : Fin 40) (n : ℕ) (hn : n ≤ 5 * 40) :
    (qExpansion 1 (levelThreeWeight125EtaForms j)).coeff n =
      ∑ i : Fin 40, (Eisenstein125Fourier.basis n i : ℂ) * (levelThreeEta125Coordinate i j : ℂ) := by
  have hp : n ≤ precision := by unfold precision; omega
  have h := alt125Matches j ⟨n, by omega⟩
  have hAt : (alt125[j.val]?.getD #[]) = alt125Column j := by simp [alt125, j.isLt]
  rw [hAt] at h
  rw [← alt125Represents j n hp, h, Int.cast_sum]
  simp only [Int.cast_mul]

#print axioms levelThreeEta63MatchesFourierTable
#print axioms levelThreeEta125MatchesFourierTable

end K124
