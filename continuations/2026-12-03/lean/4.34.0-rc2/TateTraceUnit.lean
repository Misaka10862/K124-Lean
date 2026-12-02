import TateCoefficientTraceDegree
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Sweep.PrimePowerTorsionMultiplication

open CategoryTheory AlgebraicGeometry

namespace K124
noncomputable section

theorem etaleTateSheaf_isPrimePowerTorsion (X : Scheme.{0}) (n k : ℕ) :
    Stacks.Torsion.IsPrimePowerTorsion X.smallEtaleTopology n (etaleTateSheaf X n k) :=
  Stacks.Torsion.isPrimePowerTorsion_of_nsmul_id_eq_zero _ (etaleTateSheaf_nsmul_id X n k)

theorem etaleTateSheaf_degree_isIso (X : Scheme.{0}) (n k d : ℕ) (hd : d.Coprime n) :
    IsIso (d • 𝟙 (etaleTateSheaf X n k)) :=
  Stacks.Torsion.isIso_nsmul_id_of_isPrimePowerTorsion _ hd (etaleTateSheaf_isPrimePowerTorsion X n k)

theorem integerTate63_cyclotomicDegree_isIso (ℓ : ℕ) [Fact ℓ.Prime] :
    IsIso ((ℓ - 1) • 𝟙 (etaleTateSheaf (integerPrimeInvertedSpec ℓ) ℓ 63)) := by
  apply etaleTateSheaf_degree_isIso
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : ℓ.Prime).ne_zero
  simp

#print axioms etaleTateSheaf_isPrimePowerTorsion
#print axioms integerTate63_cyclotomicDegree_isIso
end
end K124
