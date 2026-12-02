import QuillenExternalFunctor
import Quillen.Topology.ClassifyingSpace.PointedFunctor

open CategoryTheory
namespace K124.ExternalQuillen
open QuillenFreeZ Quillen.FiniteProjectiveModule
noncomputable section

instance : graphToOriginalQ.Faithful := graphToOriginalQ_fullyFaithful.faithful
instance : graphToOriginalQ.Full := graphToOriginalQ_fullyFaithful.full

private theorem coordsForChosenModule (V : Type) [AddCommGroup V] [m : Module ℤ V]
    [Module.Finite ℤ V] [Module.Projective ℤ V] :
    ∃ X : QuillenFreeZ, Nonempty (ModuleAt X ≃ₗ[ℤ] V) := by
  obtain rfl : m = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  exact QuillenFreeZ.exists_coordinateObject V

instance : graphToOriginalQ.EssSurj where
  mem_essImage Y := by
    obtain ⟨⟨B⟩⟩ := Y
    let : Module.Finite ℤ B.obj := B.property.1
    let : Module.Projective ℤ B.obj := B.property.2
    obtain ⟨X,⟨e⟩⟩ := coordsForChosenModule B.obj
    let i : coord X ≅ B := (property ℤ).isoMk e.toModuleIso
    exact ⟨X,⟨E.qIsoOfIso i⟩⟩

instance : graphToOriginalQ.IsEquivalence where

/-- An equivalence with the actual standard Q-construction on finite projective
integer modules. Full faithfulness is computed by the genuine graphs of spans. -/
def graphOriginalQEquivalence : QuillenFreeZ ≌ E.QCategory :=
  graphToOriginalQ.asEquivalence

#print axioms graphOriginalQEquivalence
end
end K124.ExternalQuillen
