import EtaleCyclotomicTwist
import TateTensorPowerCoordinates
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Sites.Point.Monoidal

/-! The actual Tate sheaf has the recursively tensor-powered roots module as its stalk. -/

namespace K124

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open scoped MonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000

variable (X : Scheme.{0}) (n : ℕ) (p : X.smallEtaleTopology.Point.{0})

private abbrev RootStalk : ModuleCat.{0} (ZMod n) :=
  (p.presheafFiber (A := ModuleCat.{0} (ZMod n))).obj (etaleRootsPresheaf X n)

private abbrev TensorStalk (k : ℕ) :=
  (p.presheafFiber (A := ModuleCat.{0} (ZMod n))).obj (etaleTatePresheaf X n k)

/-- The filtered-colimit stalk takes the pointwise Tate presheaf tensor power
to the same recursive tensor power of the actual roots stalk. -/
def etaleTatePresheafStalkIso (k : ℕ) :
    TensorStalk X n p k ≅ TateTensorPowerCoordinates.powerObj (ZMod n) (RootStalk X n p) k := by
  induction k with
  | zero =>
    exact asIso (Functor.OplaxMonoidal.η (p.presheafFiber (A := ModuleCat.{0} (ZMod n))))
  | succ k ih =>
    let P := etaleTatePresheaf X n k
    let M := etaleRootsPresheaf X n
    exact asIso (Functor.OplaxMonoidal.δ (p.presheafFiber (A := ModuleCat.{0} (ZMod n))) P M) ≪≫
      (ih ⊗ᵢ Iso.refl _)

private abbrev underlyingLift (n : ℕ) : ModuleCat.{0} (ZMod n) ⥤ AddCommGrpCat.{1} :=
  forget₂ (ModuleCat.{0} (ZMod n)) AddCommGrpCat.{0} ⋙ AddCommGrpCat.uliftFunctor.{1, 0}

/-- Sheafification gives the same stalk, with the universe lift used in the
definition of the abelian étale Tate sheaf. -/
def etaleTateSheafStalkIso (k : ℕ) :
    (p.sheafFiber (A := AddCommGrpCat.{1})).obj (etaleTateSheaf X n k) ≅
      (underlyingLift n).obj (TateTensorPowerCoordinates.powerObj (ZMod n) (RootStalk X n p) k) := by
  let P := etaleTatePresheaf X n k
  let U := underlyingLift n
  exact (p.presheafToSheafCompSheafFiberIso AddCommGrpCat.{1}).app (P ⋙ U) ≪≫
    (p.presheafFiberCompIso U).app P ≪≫ U.mapIso (etaleTatePresheafStalkIso X n p k)

#print axioms etaleTatePresheafStalkIso
#print axioms etaleTateSheafStalkIso

end

end K124
