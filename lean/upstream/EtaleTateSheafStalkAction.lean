import EtaleTateStalkAction

/-! Sheafification and forgetting scalars preserve the actual action on the Tate stalk. -/

namespace K124

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open private underlyingLift from EtaleTateTensorStalk

variable (X : Scheme.{0}) (n : ℕ) (p : X.smallEtaleTopology.Point.{0}) (u : p ⟶ p)

local notation "MR" => ModuleCat (ZMod n)
local notation "U" => underlyingLift n

private theorem actionGerm {B : Type*} [Category B] [HasColimitsOfSize.{0, 0} B]
    (P : X.Etaleᵒᵖ ⥤ B) (W : X.Etale) (w : p.fiber.obj W) :
    p.toPresheafFiber W w P ≫ u.presheafFiber.app P =
      p.toPresheafFiber W (u.hom.app W w) P := by
  simp [GrothendieckTopology.Point.Hom.presheafFiber_app]

private theorem forgetStalkComparison_action (P : X.Etaleᵒᵖ ⥤ MR) :
    (u.presheafFiber (A := AddCommGrpCat.{1})).app (P ⋙ U) ≫ (p.presheafFiberCompIso U).hom.app P =
      (p.presheafFiberCompIso U).hom.app P ≫ (U).map ((u.presheafFiber (A := MR)).app P) := by
  apply p.presheafFiber_hom_ext
  intro W w
  calc
    _ = p.toPresheafFiber W (u.hom.app W w) (P ⋙ U) ≫ (p.presheafFiberCompIso U).hom.app P := by
      rw [← Category.assoc, actionGerm X p u]
    _ = (U).map (p.toPresheafFiber W (u.hom.app W w) P) :=
      p.toPresheafFiber_presheafFiberCompIso_hom_app U W (u.hom.app W w) P
    _ = (U).map (p.toPresheafFiber W w P) ≫ (U).map ((u.presheafFiber (A := MR)).app P) := by
      rw [← (U).map_comp, actionGerm X p u]
    _ = _ := by rw [← Category.assoc, p.toPresheafFiber_presheafFiberCompIso_hom_app]

private theorem sheafifyStalkComparison_action (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{1}) :
    let i := (p.presheafToSheafCompSheafFiberIso AddCommGrpCat.{1}).app P
    (u.sheafFiber (A := AddCommGrpCat.{1})).app ((presheafToSheaf X.smallEtaleTopology _).obj P) ≫ i.hom =
      i.hom ≫ (u.presheafFiber (A := AddCommGrpCat.{1})).app P := by
  let Q := (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj P
  let i := (p.presheafToSheafCompSheafFiberIso AddCommGrpCat.{1}).app P
  let a := (u.presheafFiber (A := AddCommGrpCat.{1})).app P
  let b := (u.sheafFiber (A := AddCommGrpCat.{1})).app Q
  have hNat : i.inv ≫ b = a ≫ i.inv :=
    (u.presheafFiber (A := AddCommGrpCat.{1})).naturality (toSheafify X.smallEtaleTopology P)
  change b ≫ i.hom = i.hom ≫ a
  apply (cancel_epi i.inv).1
  rw [i.inv_hom_id_assoc, ← Category.assoc, hNat, Category.assoc, i.inv_hom_id, Category.comp_id]

/-- The actual abelian étale sheaf has the tensor action on its stalk. -/
theorem etaleTateSheafStalkIso_action (k : ℕ) :
    (u.sheafFiber (A := AddCommGrpCat.{1})).app (etaleTateSheaf X n k) ≫
        (etaleTateSheafStalkIso X n p k).hom =
      (etaleTateSheafStalkIso X n p k).hom ≫ (U).map
        (ModuleCat.ofHom (TateTensorPowerCoordinates.tensorAction
          (((u.presheafFiber (A := MR)).app (etaleRootsPresheaf X n)).hom) k)) := by
  let P := etaleTatePresheaf X n k
  let i := (p.presheafToSheafCompSheafFiberIso AddCommGrpCat.{1}).app (P ⋙ U)
  let j := (p.presheafFiberCompIso U).app P
  let e := etaleTatePresheafStalkIso X n p k
  let a := (u.sheafFiber (A := AddCommGrpCat.{1})).app (etaleTateSheaf X n k)
  let b := (u.presheafFiber (A := AddCommGrpCat.{1})).app (P ⋙ U)
  let c := (u.presheafFiber (A := MR)).app P
  let d := ModuleCat.ofHom (TateTensorPowerCoordinates.tensorAction
    (((u.presheafFiber (A := MR)).app (etaleRootsPresheaf X n)).hom) k)
  have hI : a ≫ i.hom = i.hom ≫ b := sheafifyStalkComparison_action X p u (P ⋙ U)
  have hJ : b ≫ j.hom = j.hom ≫ (U).map c := forgetStalkComparison_action X n p u P
  have hE : c ≫ e.hom = e.hom ≫ d := etaleTatePresheafStalkIso_action X n p u k
  change a ≫ (i.hom ≫ j.hom ≫ (U).map e.hom) =
    (i.hom ≫ j.hom ≫ (U).map e.hom) ≫ (U).map d
  calc
    _ = i.hom ≫ b ≫ j.hom ≫ (U).map e.hom := by rw [← Category.assoc a, hI, Category.assoc]
    _ = i.hom ≫ j.hom ≫ (U).map c ≫ (U).map e.hom := by rw [← Category.assoc b, hJ, Category.assoc]
    _ = _ := by simp only [Category.assoc, ← (U).map_comp, hE]

#print axioms etaleTateSheafStalkIso_action

end

end K124
