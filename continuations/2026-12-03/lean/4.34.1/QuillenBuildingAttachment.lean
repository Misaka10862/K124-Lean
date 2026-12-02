import IntervalSuspension
import QuillenProperRationalLayers
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

open CategoryTheory Quillen
noncomputable section
namespace K124.RankGeometry
open K124.QuillenFreeZ
universe u

/-- The full subcategory of intervals used by the original attachment has
the same objects and order-arrows as the ordinary subtype of proper intervals. -/
def properLayerModel (P : QuillenFreeZ) :
    (IntegralLayer.ProperLayer P).FullSubcategory ≌ ProperIntervals (Submodule ℚ (RationalSpace P)) := by
  let thin (x y : (IntegralLayer.ProperLayer P).FullSubcategory) : Subsingleton (x ⟶ y) :=
    ⟨fun a b => ObjectProperty.hom_ext _ (Subsingleton.elim a.hom b.hom)⟩
  let F : (IntegralLayer.ProperLayer P).FullSubcategory ⥤ ProperIntervals (Submodule ℚ (RationalSpace P)) :=
    { obj x := ⟨x.obj,x.property⟩
      map f := homOfLE (leOfHom f.hom) }
  let G : ProperIntervals (Submodule ℚ (RationalSpace P)) ⥤ (IntegralLayer.ProperLayer P).FullSubcategory :=
    { obj x := ⟨x.val,x.property⟩
      map f := ObjectProperty.homMk (homOfLE (leOfHom f)) }
  exact { functor := F
          inverse := G
          unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
          counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _) }

abbrev rationalBuilding (P : QuillenFreeZ) := Building (Submodule ℚ (RationalSpace P))

/-- For every positive target rank, the classifying space of the actual lower-rank
integral Quillen overcategory has the homotopy type of the two-cone poset on the
proper nonzero subspaces of the rationalized target. -/
def rankAttachmentSuspension (P : QuillenFreeZ) (hr : 0 < P.rank) :
    ContinuousMap.HomotopyEquiv
      (ClassifyingSpace (IntegralLayer.LowerRank P).FullSubcategory)
      (ClassifyingSpace (TwinCone (rationalBuilding P))) := by
  have hdim : Module.finrank ℚ (RationalSpace P) = P.rank := by
    simp [RationalSpace,ModuleAt]
  let : Nontrivial (RationalSpace P) := Module.nontrivial_of_finrank_pos (hdim ▸ hr)
  exact (equivalenceClassifyingHomotopyEquiv
    ((IntegralLayer.rankAttachmentEquivalence P).trans (properLayerModel P))).trans intervalSuspensionEquiv

#print axioms rankAttachmentSuspension
end K124.RankGeometry
