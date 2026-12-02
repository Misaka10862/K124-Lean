import ArithmeticDivisorCohomology
import ArithmeticDivisorSequence
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

noncomputable section
universe u
namespace K124.Purity
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology
attribute [local instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

/-- The first factor of restriction to the generic point, obtained from the divisor sequence. -/
theorem genericDirectImage_H2_injective (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X]
    [IsNormal X] [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
    (hdim : topologicalKrullDim X = 1) :
    Function.Injective (Sheaf.H.map
      (multiplicativeDirectImageComparison.{u,u+1} (genericPointInclusion X)) 2) := by
  let C := (constantSheaf X.smallEtaleTopology Ab.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} ℤ))
  have h := (ShortComplex.ab_exact_iff_function_exact _).1
    (Ext.covariant_sequence_exact₁' C (divisorSequence_shortExact hdim) 1 2 rfl)
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨w,hw⟩ := (h z).mp hz
  have := closedPointDivisorSheaf_H1 X
  obtain rfl : w = 0 := Subsingleton.elim _ _
  change z = 0
  exact hw.symm.trans (map_zero _)

#print axioms genericDirectImage_H2_injective
end K124.Purity
end
