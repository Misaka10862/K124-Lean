import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homotopy.HomotopyGroup

-- Retain the original finite-coordinate model of the real simplex.
set_option linter.deprecated false

namespace K124

open CategoryTheory Opposite

universe u v

noncomputable section

namespace SimplicialRealization

/-- A labelled point in a real standard simplex. -/
abbrev Cell (X : SSet.{u}) := Σ n : SimplexCategory, X.obj (op n) × stdSimplex ℝ (Fin (n.len + 1))

/-- The identifications in the coend of a simplicial set with the real
topological simplices. This uses all monotone maps in the simplex category. -/
inductive Attachment (X : SSet.{u}) : Cell X → Cell X → Prop
  | map {n m : SimplexCategory} (f : n ⟶ m) (x : X.obj (op m))
      (t : stdSimplex ℝ (Fin (n.len + 1))) :
      Attachment X ⟨n, X.map f.op x, t⟩ ⟨m, x, stdSimplex.map f.toOrderHom t⟩

/-- The point set of the geometric realization. -/
def Space (X : SSet.{u}) := Quot (Attachment X)

/-- The characteristic map of the simplex labelled by `x`. -/
def simplex (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n))
    (t : stdSimplex ℝ (Fin (n.len + 1))) : Space X :=
  Quot.mk (Attachment X) ⟨n, x, t⟩

/-- The geometric realization has the final topology of the simplex maps. -/
instance (X : SSet.{u}) : TopologicalSpace (Space X) :=
  ⨆ (n : SimplexCategory) (x : X.obj (op n)), TopologicalSpace.coinduced (simplex X n x) inferInstance

theorem simplex_continuous (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n)) :
    Continuous (simplex X n x) :=
  continuous_iSup_rng (i := n) (continuous_iSup_rng (i := x) continuous_coinduced_rng)

/-- The topology is characterized by continuity on every labelled simplex. -/
theorem continuous_iff (X : SSet.{u}) {Y : Type v} [TopologicalSpace Y] (f : Space X → Y) :
    Continuous f ↔ ∀ (n : SimplexCategory) (x : X.obj (op n)), Continuous (f ∘ simplex X n x) := by
  change @Continuous _ _ (⨆ (n : SimplexCategory) (x : X.obj (op n)),
    TopologicalSpace.coinduced (simplex X n x) inferInstance) _ f ↔ _
  rw [continuous_iSup_dom]
  refine forall_congr' fun n => ?_
  rw [continuous_iSup_dom]
  exact forall_congr' fun _ => continuous_coinduced_dom

theorem simplex_map (X : SSet.{u}) {n m : SimplexCategory} (f : n ⟶ m) (x : X.obj (op m))
    (t : stdSimplex ℝ (Fin (n.len + 1))) :
    simplex X n (X.map f.op x) t = simplex X m x (stdSimplex.map f.toOrderHom t) :=
  Quot.sound (Attachment.map f x t)

/-- The classifying space of a category is the realization of its nerve. -/
abbrev ClassifyingSpace (C : Type u) [Category.{v} C] := Space (CategoryTheory.nerve C)

/-- The vertex in the classifying space corresponding to `c`. -/
def classifyingVertex (C : Type u) [Category.{v} C] (c : C) : ClassifyingSpace C :=
  simplex (CategoryTheory.nerve C) (SimplexCategory.mk 0) (ComposableArrows.mk₀ c)
    (stdSimplex.vertex (S := ℝ) 0)

#print axioms simplex_continuous
#print axioms continuous_iff
#print axioms simplex_map
#print axioms classifyingVertex

end SimplicialRealization

end
end K124
