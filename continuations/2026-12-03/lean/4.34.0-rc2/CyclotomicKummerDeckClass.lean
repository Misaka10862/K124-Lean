import CyclotomicKummerGeometricDeck
import CyclotomicDeckCohomology

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
noncomputable section
namespace K124
open private cohomologyMap_nsmul_id from EtaleKummerPowerAction
local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

private theorem cohomologyDeckSquare {X : Scheme.{0}} (d : X ⟶ X)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}} (c : F ⟶ G) (t : (smallEtalePullbackAb d).obj G ⟶ G)
    (r : (smallEtalePullbackAb d).obj F ⟶ F) (a : ℕ)
    (h : (smallEtalePullbackAb d).map c ≫ t = a • (r ≫ c))
    (i : ℕ) (x : Sheaf.H.{1} F i) :
    etaleCohomologyPullback d t i (Sheaf.H.map c i x) =
      a • Sheaf.H.map c i (etaleCohomologyPullback d r i x) := by
  change etaleCohomologyPullback d t i (x.comp (Abelian.Ext.mk₀ c) (add_zero i)) = _
  rw [etaleCohomologyPullback_mk₀_comp, h]
  have ha : a • (r ≫ c) = (r ≫ c) ≫ (a • 𝟙 G) := by rw [Preadditive.comp_nsmul, Category.comp_id]
  rw [ha, ← etaleCohomologyPullback_comp_mk₀, ← etaleCohomologyPullback_comp_mk₀]
  exact cohomologyMap_nsmul_id G a i _

/-- Changing from weight k to geometric Kummer cohomology intertwines the actual
deck action with multiplication by u^(1-k), in every cohomological degree. -/
theorem primeDeck_kummer_cohomology (ℓ : ℕ) [Fact ℓ.Prime] (u : (ZMod ℓ)ˣ) (k i : ℕ)
    (x : Sheaf.H.{1} (etaleTateSheaf (integralRootCover ℓ) ℓ k) i) :
    let d := (primeCyclotomicDeck ℓ u).hom
    let c := (coverTateIsoKummer ℓ k).hom
    etaleCohomologyPullback d (cyclotomicKummerDeckMap ℓ u) i (Sheaf.H.map c i x) =
      cyclotomicKummerScalar ℓ u k •
        Sheaf.H.map c i (etaleCohomologyPullback d (etalePullbackTateSheafIso d ℓ k).hom i x) :=
  cohomologyDeckSquare _ _ _ _ _ (primeDeck_kummer_square ℓ u k) i x

/-- The form of the restricted class used in the compositionality theorem for H². -/
theorem restrictionToKummer_asPullback (ℓ : ℕ) [Fact ℓ.Prime] (x : integerEtaleH2Twist63 ℓ) :
    integerTate63RestrictionToKummer ℓ x =
      etaleCohomologyPullback (integerCyclotomicProjection ℓ)
        (integerCyclotomicPullbackTateIsoKummer ℓ 63).hom 2 x := by
  change (etaleCohomologyPullback (integerCyclotomicProjection ℓ) (𝟙 _) 2 x).comp
    (Abelian.Ext.mk₀ (integerCyclotomicPullbackTateIsoKummer ℓ 63).hom) (add_zero 2) = _
  rw [etaleCohomologyPullback_comp_mk₀, Category.id_comp]

theorem integerCyclotomicPullbackTateIsoKummer_hom (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    (integerCyclotomicPullbackTateIsoKummer ℓ k).hom =
      (etalePullbackTateSheafIso (integerCyclotomicProjection ℓ) ℓ k).hom ≫ (coverTateIsoKummer ℓ k).hom :=
  Category.assoc _ _ _

#print axioms primeDeck_kummer_cohomology
#print axioms restrictionToKummer_asPullback
end K124
end
