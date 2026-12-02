import TatePullbackComposition
import CyclotomicDeckCohomology
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
noncomputable section
namespace K124
local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

private theorem factor {C : Type*} [Category C] [Preadditive C] (D : C ⥤ C)
    {A B G : C} (E : A ⟶ B) (c : B ⟶ G) (g : A ⟶ G) (hg : g = E ≫ c)
    (z : D.obj A ⟶ A) (r : D.obj B ⟶ B) (t : D.obj G ⟶ G) (a : ℕ)
    (h₁ : D.map E ≫ r = z ≫ E) (h₂ : D.map c ≫ t = a • (r ≫ c)) :
    D.map g ≫ t = z ≫ g ≫ (a • 𝟙 G) := by
  subst g
  rw [D.map_comp, Category.assoc, h₂, Preadditive.comp_nsmul, ← Category.assoc (D.map E), h₁,
    Category.assoc, Preadditive.comp_nsmul, Category.comp_id, Preadditive.comp_nsmul]

theorem tateRestriction_coefficient_scalar {X Y : Scheme.{0}} (f : Y ⟶ X) (d : Y ⟶ Y)
    (hd : f = d ≫ f) [Etale f] [Etale d] (p k : ℕ) (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{1})
    (c : etaleTateSheaf Y p k ⟶ G) (g : (smallEtalePullbackAb f).obj (etaleTateSheaf X p k) ⟶ G)
    (hg : g = (etalePullbackTateSheafIso f p k).hom ≫ c)
    (t : (smallEtalePullbackAb d).obj G ⟶ G) (a : ℕ)
    (sq : (smallEtalePullbackAb d).map c ≫ t = a • ((etalePullbackTateSheafIso d p k).hom ≫ c)) :
    (smallEtalePullbackAb d).map g ≫ t =
      (smallEtalePullbackAbComp' d f f hd).hom.app (etaleTateSheaf X p k) ≫ g ≫ (a • 𝟙 G) :=
  factor _ _ c g hg _ _ t a (etalePullbackTateSheafIso_comp d f f hd p k).symm sq

theorem tateRestriction_class_scalar {X Y : Scheme.{0}} (f : Y ⟶ X) (d : Y ⟶ Y)
    (hd : f = d ≫ f) [Etale f] [Etale d] (p k : ℕ) (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{1})
    (c : etaleTateSheaf Y p k ⟶ G) (g : (smallEtalePullbackAb f).obj (etaleTateSheaf X p k) ⟶ G)
    (hg : g = (etalePullbackTateSheafIso f p k).hom ≫ c)
    (t : (smallEtalePullbackAb d).obj G ⟶ G) (a : ℕ)
    (sq : (smallEtalePullbackAb d).map c ≫ t = a • ((etalePullbackTateSheafIso d p k).hom ≫ c))
    (i : ℕ) (x : Sheaf.H.{1} (etaleTateSheaf X p k) i) :
    etaleCohomologyPullback d t i (etaleCohomologyPullback f g i x) = a • etaleCohomologyPullback f g i x :=
  restriction_deck_scalar f (etaleTateSheaf X p k) G g d hd t a
    (tateRestriction_coefficient_scalar f d hd p k G c g hg t a sq) i x

#print axioms tateRestriction_class_scalar
end K124
end
