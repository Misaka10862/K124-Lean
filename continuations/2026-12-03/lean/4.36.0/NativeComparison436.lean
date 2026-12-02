import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import FieldEtaleBrauer
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.MultiplicativeSheaf

open AlgebraicGeometry CategoryTheory Stacks.Kummer EtaleCohomology
universe u v
namespace K124.Native436
noncomputable section

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

/-- The actual Stacks presheaf agrees by reduction, including its action on
arrows, with the lift of NYLL's actual multiplicative group presheaf. -/
theorem stacksUnitsPresheaf_eq (X : Scheme.{u}) :
    multiplicativePresheaf.{u,v} X =
    (etaleMultiplicativeGroupSheaf X).obj ⋙ AddCommGrpCat.uliftFunctor.{max (u + 1) v, u} := rfl

/-- Equality of the two genuine sheaves in one coefficient universe. -/
theorem stacksUnitsSheaf_eq_lift (X : Scheme.{u}) :
    multiplicativeSheaf.{u,v} X =
      (sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{max (u + 1) v, u}).obj
          (etaleMultiplicativeGroupSheaf X) := ObjectProperty.FullSubcategory.ext rfl

instance hasExtHigh (X : Scheme.{u}) :
    HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) := by
  let : IsGrothendieckAbelian.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u+1,u+1,u,u+2,u+1} X.smallEtaleTopology AddCommGrpCat.{u+1}
  exact IsGrothendieckAbelian.hasExt.{u+1,u+1,u+2} _

/-- On the small étale site, H in any degree agrees with H of the canonical
coefficient lift. The coefficient universe on both sides is u+1. -/
def stacksUnitsH_eq_lift (X : Scheme.{u}) (n : ℕ) :
    (multiplicativeSheaf.{u,0} X).H.{u+1} n ≃+
      Sheaf.H.{u+1} ((sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u+1,u}).obj
        (etaleMultiplicativeGroupSheaf X)) n := by
  rw [stacksUnitsSheaf_eq_lift]

#print axioms stacksUnitsPresheaf_eq
#print axioms stacksUnitsSheaf_eq_lift
#print axioms hasExtHigh
#print axioms stacksUnitsH_eq_lift
#check @K124.fieldEtaleUnitsH2BrauerEquiv

end
end K124.Native436
