import EtaleRootsRepresentable

/-! The abelian roots-of-unity sheaf and the first Tate twist. -/

namespace K124

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory

noncomputable section

private def etaleAbelianRootsPresheaf (X : Scheme.{0}) (n : ℕ) :
    X.Etaleᵒᵖ ⥤ AddCommGrpCat.{1} :=
  etaleRootsPresheaf X (n + 1) ⋙ forget₂ (ModuleCat (ZMod (n + 1))) AddCommGrpCat.{0} ⋙
    AddCommGrpCat.uliftFunctor.{1, 0}

/-- The actual roots of unity form an abelian sheaf on the small étale site. -/
def etaleAbelianRootsSheaf (X : Scheme.{0}) (n : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{1} := by
  refine ⟨etaleAbelianRootsPresheaf X n, ?_⟩
  apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{1})).2
  change Presheaf.IsSheaf X.smallEtaleTopology
    ((etaleRootsPresheaf X (n + 1) ⋙ forget (ModuleCat (ZMod (n + 1)))) ⋙
      CategoryTheory.uliftFunctor.{1})
  rw [isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_comp_uliftFunctor_iff]
  exact (isSheaf_iff_isSheaf_of_type _ _).1 (etaleRootsPresheaf_isSheaf X n)

/-- At weight one, the tensor-power construction gives the abelian roots-of-unity sheaf. -/
def etaleFirstTateIsoRoots (X : Scheme.{0}) (n : ℕ) :
    etaleTateSheaf X (n + 1) 1 ≅ etaleAbelianRootsSheaf X n := by
  let U := forget₂ (ModuleCat (ZMod (n + 1))) AddCommGrpCat.{0} ⋙
    AddCommGrpCat.uliftFunctor.{1, 0}
  let α := Functor.isoWhiskerRight (λ_ (etaleRootsPresheaf X (n + 1))) U
  exact (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}).mapIso α ≪≫
    (sheafificationIso (etaleAbelianRootsSheaf X n)).symm

#print axioms etaleAbelianRootsSheaf
#print axioms etaleFirstTateIsoRoots

end

end K124
