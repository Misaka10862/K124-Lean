import QuillenStandardRealization
import QuillenExternalCategoryEquivalence
import Quillen.Topology.ClassifyingSpace.UniverseHomotopy
import Quillen.Topology.HomotopyGroups.PathTransportGroup
import K124CanonicalOpenMap
open CategoryTheory CategoryTheory.Limits CategoryTheory.ExactCategory
open scoped Simplicial ZeroObject
namespace K124.ExternalQuillen
open K124.SimplicialRealization
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


/-- The unit of the singular realization adjunction labels the same canonical vertex
as the image of the unique point of the realized standard zero-simplex. -/
private theorem vertex_exact {X : SSet.{0}} (x : X _⦋0⦌) :
    TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app X).app _ x) = Quillen.realizationPoint x := by
  let v : (Δ[0] : SSet.{0}) ⟶ X := SSet.yonedaEquiv.symm x
  have h := (sSetTopAdj.homEquiv_naturality_left v (𝟙 (SSet.toTop.obj X))).symm
  rw [Category.comp_id,sSetTopAdj_homEquiv_stdSimplex_zero] at h
  have he := congrArg (fun m : (Δ[0] : SSet.{0}) ⟶ TopCat.toSSet.obj (SSet.toTop.obj X) =>
    SSet.yonedaEquiv m) h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at he
  apply TopCat.toSSetObj₀Equiv.symm.injective
  rw [Equiv.symm_apply_apply]
  simp only [v, Equiv.apply_symm_apply, Adjunction.homEquiv_id] at he
  refine he.trans ?_
  apply congrArg TopCat.toSSetObj₀Equiv.symm
  change SSet.toTop.map v _ = SSet.toTop.map v _
  exact congrArg (SSet.toTop.map v) (Subsingleton.elim _ _)

private theorem zero_point_eq : standardZeroVertex = Quillen.classifyingSpacePoint QuillenFreeZ.zeroObject :=
  vertex_exact (Quillen.nerveVertex QuillenFreeZ.zeroObject)

private theorem coordinate_zero_isZero : IsZero (coord QuillenFreeZ.zeroObject) := by
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact @Subsingleton.elim (Fin 0 → ℤ) _ _ _

/-- Comparison of the handoff's actual IntegerK124 (the unchanged QuillenFreeZ source)
with the original upstream finite-projective K-group, including the zero-point path. -/
def integerK124OriginalProjectiveEquiv : IntegerK124 ≃+ Additive (E.K 124) := by
  let c := QuillenFreeZ.zeroObject
  let e := Quillen.equivalenceClassifyingHomotopyEquivUniversal graphOriginalQEquivalence
  have h : e.toFun standardZeroVertex = Quillen.classifyingSpacePoint (qobj c) := by
    rw [zero_point_eq]
    exact Quillen.classifyingSpaceMapUniversal_point graphToOriginalQ c
  let α := E.qIsoOfIso (coordinate_zero_isZero.iso (isZero_zero _))
  let path := Quillen.classifyingSpacePath α.hom
  exact integerK124StandardRealizationEquiv.trans
    ((Quillen.homotopyEquivPiEquiv e h 124).trans (Quillen.pathTransportMulEquiv path 124)).toAdditive

/-- Direct K/G comparison in the original degree of the project. -/
def integerK124FiniteModuleGEquiv : IntegerK124 ≃+
    Additive (Quillen.FiniteModuleLocalization.G ℤ 124) :=
  integerK124OriginalProjectiveEquiv.trans (K124NativeResolution.projectiveKToG ℤ 124).toAdditive

#print axioms integerK124OriginalProjectiveEquiv
#print axioms integerK124FiniteModuleGEquiv
end
end K124.ExternalQuillen
