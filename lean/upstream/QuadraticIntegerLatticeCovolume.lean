import GaussianField
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Development.AutomorphicArithmetic.AutomorphicVarieties.HeightAndVanishing.SplittingFieldIsoQuadratic

namespace K124

open NumberField UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
open scoped Classical

/-- The canonical embedded Gaussian integer lattice has covolume one. -/
theorem gaussianIntegerLatticeCovolume :
    ZLattice.covolume (E := mixedEmbedding.mixedSpace GaussianField)
      (mixedEmbedding.integerLattice GaussianField) MeasureTheory.volume = 1 := by
  have hc : InfinitePlace.nrComplexPlaces GaussianField = 1 :=
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two
      (n := 4) (K := GaussianField)).trans (by decide)
  rw [mixedEmbedding.covolume_integerLattice, hc, gaussianDiscriminant]
  norm_num

/-- The canonical embedded Eisenstein integer lattice has covolume `√3 / 2`. -/
theorem eisensteinIntegerLatticeCovolume :
    ZLattice.covolume (E := mixedEmbedding.mixedSpace (Kstar 3))
      (mixedEmbedding.integerLattice (Kstar 3)) MeasureTheory.volume = Real.sqrt 3 / 2 := by
  obtain ⟨hd, hComplex, hRank, -⟩ := kstar 3 Nat.prime_three (by norm_num)
  letI : IsTotallyComplex (Kstar 3) := hComplex
  have hc : InfinitePlace.nrComplexPlaces (Kstar 3) = 1 := by
    have := IsTotallyComplex.finrank (K := Kstar 3)
    omega
  rw [mixedEmbedding.covolume_integerLattice, hc, hd]
  norm_num [div_eq_mul_inv, mul_comm]

#print axioms gaussianIntegerLatticeCovolume
#print axioms eisensteinIntegerLatticeCovolume

end K124
