import CyclotomicDeckTensorGenerators

noncomputable section
namespace K124
open AlgebraicGeometry CategoryTheory Opposite Stacks.EtaleCohomology
open scoped MonoidalCategory
open private unitPresheaf modLift unitLiftConstIso from CyclotomicCoverTensorPowers
open private tatePresheafRestrictIso resSite moduleUnderlying from CyclotomicPullbackConstantTate

theorem primeDeck_tensorGenerator_presheaf (n : ℕ) [Fact (n+1).Prime] (u : (ZMod (n+1))ˣ) (k : ℕ) :
    let ℓ := n+1
    let X := integralRootCover ℓ
    let d := (primeCyclotomicDeck ℓ u).hom
    let g := tateTensorGenerator X ℓ (primeRootModuleGenerator n) k
    Functor.whiskerLeft (resSite d) g ≫ (tatePresheafRestrictIso d ℓ k).hom =
      ((u : ZMod ℓ)^k).val • ((tatePresheafRestrictIso d ℓ 0).hom ≫ g) := by
  dsimp only
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have h := primeDeck_tensorGenerator_one n u V.unop k
  dsimp only at h
  rw [← ZMod.natCast_zmod_val ((u : ZMod (n+1)) ^ k), Nat.cast_smul_eq_nsmul] at h
  exact h

section Restriction
variable {X Y : Scheme.{0}} (d : Y ⟶ X) [Etale d]
private abbrev S (X : Scheme.{0}) := presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}
private abbrev preRestr :=
  (Functor.whiskeringLeft _ _ AddCommGrpCat.{1}).obj (resSite d)

private def pullSheafifyIso :
    S X ⋙ smallEtalePullbackAb d ≅ preRestr d ⋙ S Y :=
  Functor.isoWhiskerLeft (S X)
    ((smallEtaleAdjunctionAb d).leftAdjointUniq (etaleRestrictionAbelianDirectImageAdj.{0,0} d)) ≪≫
    ((Scheme.Etale.smallEtaleCompose d).pushforwardContinuousSheafificationCompatibility
      AddCommGrpCat.{1} Y.smallEtaleTopology X.smallEtaleTopology).symm

private abbrev absTatePre (X : Scheme.{0}) (ℓ k : ℕ) :=
  etaleTatePresheaf X ℓ k ⋙ modLift ℓ

private def absRestr (ℓ k : ℕ) :
    (preRestr d).obj (absTatePre X ℓ k) ≅ absTatePre Y ℓ k :=
  (Functor.associator (resSite d) (etaleTatePresheaf X ℓ k) (modLift ℓ)).symm ≪≫
    Functor.isoWhiskerRight (tatePresheafRestrictIso d ℓ k) (modLift ℓ)

private theorem pullTateIso_hom_formula (ℓ k : ℕ) :
    (etalePullbackTateSheafIso d ℓ k).hom =
      (pullSheafifyIso d).hom.app _ ≫ (S Y).map (absRestr d ℓ k).hom := by
  change _ ≫ _ ≫ _ = (_ ≫ _) ≫ _
  exact (Category.assoc _ _ _).symm

private theorem pullSheafify_scalar {P Q : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{1}}
    {P' Q' : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{1}} (g : P ⟶ Q) (g' : P' ⟶ Q')
    (r : (preRestr d).obj P ⟶ P') (s : (preRestr d).obj Q ⟶ Q') (a : ℕ)
    (h : (preRestr d).map g ≫ s = a • (r ≫ g')) :
    (smallEtalePullbackAb d).map ((S X).map g) ≫ ((pullSheafifyIso d).hom.app Q ≫ (S Y).map s) =
      a • (((pullSheafifyIso d).hom.app P ≫ (S Y).map r) ≫ (S Y).map g') := by
  calc
    _ = (pullSheafifyIso d).hom.app P ≫ (S Y).map ((preRestr d).map g ≫ s) := by
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun t => t ≫ (S Y).map s) ((pullSheafifyIso d).hom.naturality g)
    _ = _ := by rw [h, Functor.map_nsmul, Functor.map_comp, Preadditive.comp_nsmul, Category.assoc]
end Restriction

private def primeCoverAbelianTensorGenerator (n : ℕ) [Fact (n+1).Prime] (k : ℕ) :
    absTatePre (integralRootCover (n+1)) (n+1) 0 ⟶ absTatePre (integralRootCover (n+1)) (n+1) k :=
  Functor.whiskerRight (tateTensorGenerator _ (n+1) (primeRootModuleGenerator n) k) (modLift (n+1))

/-- The map of sheaves is built by sheafifying the actual tensor generator.
Its source is the project's degree-zero coefficient. -/
def primeCoverTensorFromUnit (n : ℕ) [Fact (n+1).Prime] (k : ℕ) :
    etaleTateSheaf (integralRootCover (n+1)) (n+1) 0 ⟶ etaleTateSheaf (integralRootCover (n+1)) (n+1) k :=
  (S _).map (primeCoverAbelianTensorGenerator n k)

theorem primeDeck_tensorGenerator_sheaf (n : ℕ) [Fact (n+1).Prime] (u : (ZMod (n+1))ˣ) (k : ℕ) :
    let ℓ := n+1
    let d := (primeCyclotomicDeck ℓ u).hom
    (smallEtalePullbackAb d).map (primeCoverTensorFromUnit n k) ≫ (etalePullbackTateSheafIso d ℓ k).hom =
      ((u : ZMod ℓ)^k).val • ((etalePullbackTateSheafIso d ℓ 0).hom ≫ primeCoverTensorFromUnit n k) := by
  dsimp only
  rw [pullTateIso_hom_formula, pullTateIso_hom_formula]
  apply pullSheafify_scalar
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  apply ULift.ext
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (primeDeck_tensorGenerator_presheaf n u k) V) x.down

#print axioms primeDeck_tensorGenerator_sheaf
#print axioms primeDeck_tensorGenerator_presheaf
end K124
end
