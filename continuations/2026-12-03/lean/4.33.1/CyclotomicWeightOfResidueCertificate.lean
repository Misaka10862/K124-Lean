import CyclotomicWeightPlusClass62

namespace K124
open NumberField Fermat.Irregular.CircularUnitResidues
open Fermat.Irregular.CircularUnitFamily Fermat.Irregular.SinnottIndex
open Fermat.Irregular.CyclotomicSinnottBridgePrime
noncomputable section

/-- An explicit finite residue matrix at an auxiliary prime certifies the
weight -62 class-group conclusion for its coefficient prime. -/
theorem cyclotomicWeightNeg62_zero_of_residueCertificate
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : 2 < p)
    (cert : Certificate p q) (hdet : cert.matrix.det ≠ 0)
    (C : IntermediateField ℚ Ω) [NumberField C] [IsCyclotomicExtension {p} ℚ C] [Normal ℚ C]
    (v : cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω p C)) : v = 0 := by
  let : Fact (2 < p) := ⟨hp⟩
  let : IsCMField C := IsCyclotomicExtension.Rat.isCMField C (S := {p}) ⟨p, by simp, hp⟩
  let ζ := IsCyclotomicExtension.zeta p ℚ C
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ C
  apply cyclotomicWeightNeg62_zero_of_plusClassNumber Ω p C hp _ v
  rw [← circularUnit_realIndex_eq_classNumber (p := p) (K := C) hζ]
  exact cert.not_dvd_circularUnitFamily_real_index hζ hdet

#print axioms cyclotomicWeightNeg62_zero_of_residueCertificate
end
end K124
