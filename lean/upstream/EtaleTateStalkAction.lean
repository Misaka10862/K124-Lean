import EtaleTateTensorStalk
import Mathlib.CategoryTheory.Sites.Point.Category

/-! Equivariance of the étale Tate stalk under morphisms of the site point. -/

namespace K124

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits MonoidalCategory
open scoped MonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000

variable (X : Scheme.{0}) (n : ℕ) (p : X.smallEtaleTopology.Point.{0})

local notation "MR" => ModuleCat (ZMod n)
local notation "F" => p.presheafFiber (A := MR)
local notation "T" => etaleTatePresheaf X n
local notation "M" => etaleRootsPresheaf X n

@[reassoc]
private theorem pointPresheafAction_germ (u : p ⟶ p) (P : X.Etaleᵒᵖ ⥤ MR)
    (U : X.Etale) (x : p.fiber.obj U) :
    p.toPresheafFiber U x P ≫ u.presheafFiber.app P =
      p.toPresheafFiber U (u.hom.app U x) P := by
  simp [GrothendieckTopology.Point.Hom.presheafFiber_app]

private theorem pointPresheafAction_unit (u : p ⟶ p) :
    u.presheafFiber.app (𝟙_ (X.Etaleᵒᵖ ⥤ MR)) ≫ OplaxMonoidal.η F = OplaxMonoidal.η F := by
  apply p.presheafFiber_hom_ext
  intro U x
  rw [pointPresheafAction_germ_assoc, p.toPresheafFiber_η, p.toPresheafFiber_η]

private theorem pointPresheafAction_tensor (u : p ⟶ p) (P Q : X.Etaleᵒᵖ ⥤ MR) :
    u.presheafFiber.app (P ⊗ Q) ≫ OplaxMonoidal.δ F P Q =
      OplaxMonoidal.δ F P Q ≫ (u.presheafFiber.app P ⊗ₘ u.presheafFiber.app Q) := by
  apply p.presheafFiber_hom_ext
  intro U x
  rw [pointPresheafAction_germ_assoc, p.toPresheafFiber_δ, p.toPresheafFiber_δ_assoc,
    tensorHom_comp_tensorHom, pointPresheafAction_germ, pointPresheafAction_germ]

/-- The tensor identification carries the action of a point morphism to the
recursive tensor action induced by its map on the roots stalk. -/
theorem etaleTatePresheafStalkIso_action (u : p ⟶ p) (k : ℕ) :
    u.presheafFiber.app (T k) ≫ (etaleTatePresheafStalkIso X n p k).hom =
      (etaleTatePresheafStalkIso X n p k).hom ≫
        ModuleCat.ofHom (TateTensorPowerCoordinates.tensorAction
          ((u.presheafFiber (A := MR)).app M).hom k) := by
  induction k with
  | zero =>
    change u.presheafFiber.app (𝟙_ (X.Etaleᵒᵖ ⥤ MR)) ≫ OplaxMonoidal.η F =
      OplaxMonoidal.η F ≫ 𝟙 _
    rw [Category.comp_id]
    exact pointPresheafAction_unit X n p u
  | succ k ih =>
    let e := etaleTatePresheafStalkIso X n p k
    let g := u.presheafFiber.app M
    let a := ModuleCat.ofHom (TateTensorPowerCoordinates.tensorAction g.hom k)
    change u.presheafFiber.app (T k ⊗ M) ≫ OplaxMonoidal.δ F (T k) M ≫ (e.hom ⊗ₘ 𝟙 _) =
      (OplaxMonoidal.δ F (T k) M ≫ (e.hom ⊗ₘ 𝟙 _)) ≫ (a ⊗ₘ g)
    rw [← Category.assoc (u.presheafFiber.app (T k ⊗ M)), pointPresheafAction_tensor X n p u]
    simp only [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    exact congrArg (fun f => OplaxMonoidal.δ F (T k) M ≫ (f ⊗ₘ g)) ih

#print axioms etaleTatePresheafStalkIso_action

end

end K124
