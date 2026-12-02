import CyclotomicDeckCharacter
import CyclotomicPullbackConstantTate
import EtaleKummerPowerAction

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
noncomputable section
namespace K124
open private cohomologyMap_nsmul_id from EtaleKummerPowerAction

/-- A square on coefficient sheaves gives a scalar on the image of cohomological
restriction. The scalar is an ordinary natural multiple on the underlying abelian groups. -/
theorem restriction_deck_scalar {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{1})
    (c : (smallEtalePullbackAb f).obj F ⟶ G)
    (d : Y ⟶ Y) (hd : f = d ≫ f) (t : (smallEtalePullbackAb d).obj G ⟶ G) (a : ℕ)
    (h : (smallEtalePullbackAb d).map c ≫ t =
      (smallEtalePullbackAbComp' d f f hd).hom.app F ≫ c ≫ (a • 𝟙 G))
    (i : ℕ) (x : Sheaf.H.{1} F i) :
    etaleCohomologyPullback d t i (etaleCohomologyPullback f c i x) =
      a • etaleCohomologyPullback f c i x := by
  rw [etaleCohomologyPullback_comp d f f hd, h]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [← etaleCohomologyPullback_comp_mk₀]
  exact cohomologyMap_nsmul_id G a i _

#print axioms restriction_deck_scalar
end K124
