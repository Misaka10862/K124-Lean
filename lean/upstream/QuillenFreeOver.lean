import SimplicialRealization
import Mathlib.LinearAlgebra.Prod

namespace K124

open CategoryTheory

noncomputable section

/-- The free-module skeleton over the indicated ring, with its rank as object. -/
structure QuillenFreeOver (R : Type) where
  rank : ℕ

namespace QuillenFreeOver

variable {R : Type} [CommRing R]

abbrev ModuleAt (X : QuillenFreeOver R) := Fin X.rank → R

/-- A roof from `X` to `Y` is recorded by the graph of a surjection to `X`
defined on a saturated submodule of `Y`. Over a principal ideal domain, these
saturated submodules of finite free modules are the direct summands. -/
structure Roof (X Y : QuillenFreeOver R) where
  graph : Submodule R (ModuleAt Y × ModuleAt X)
  singleValued : ∀ {y x x'}, (y, x) ∈ graph → (y, x') ∈ graph → x = x'
  saturated : ∀ (n : R), n ≠ 0 → ∀ y,
    (∃ x, (n • y, x) ∈ graph) → ∃ x, (y, x) ∈ graph
  surjective : ∀ x, ∃ y, (y, x) ∈ graph

theorem Roof.ext_graph {X Y : QuillenFreeOver R} {f g : Roof X Y} (h : f.graph = g.graph) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

private def diagonal (X : QuillenFreeOver R) : Submodule R (ModuleAt X × ModuleAt X) :=
  LinearMap.ker (LinearMap.fst R (ModuleAt X) (ModuleAt X) - LinearMap.snd R (ModuleAt X) (ModuleAt X))

private theorem mem_diagonal (X : QuillenFreeOver R) (x y : ModuleAt X) :
    (y, x) ∈ diagonal X ↔ y = x := by
  change y - x = 0 ↔ y = x
  exact sub_eq_zero

private def identity (X : QuillenFreeOver R) : Roof X X where
  graph := diagonal X
  singleValued := fun h h' => ((mem_diagonal _ _ _).1 h).symm.trans ((mem_diagonal _ _ _).1 h')
  saturated := fun _ _ y _ => ⟨y, (mem_diagonal _ _ _).2 rfl⟩
  surjective := fun x => ⟨x, (mem_diagonal _ _ _).2 rfl⟩

private def compositeGraph {X Y Z : QuillenFreeOver R} (f : Roof X Y) (g : Roof Y Z) :
    Submodule R (ModuleAt Z × ModuleAt X) where
  carrier := {p | ∃ y, (p.1, y) ∈ g.graph ∧ (y, p.2) ∈ f.graph}
  zero_mem' := ⟨0, g.graph.zero_mem, f.graph.zero_mem⟩
  add_mem' := by
    rintro p q ⟨y, hg, hf⟩ ⟨z, hg', hf'⟩
    exact ⟨y + z, g.graph.add_mem hg hg', f.graph.add_mem hf hf'⟩
  smul_mem' := by
    rintro n p ⟨y, hg, hf⟩
    exact ⟨n • y, g.graph.smul_mem n hg, f.graph.smul_mem n hf⟩

private def compose {X Y Z : QuillenFreeOver R} (f : Roof X Y) (g : Roof Y Z) : Roof X Z where
  graph := compositeGraph f g
  singleValued := by
    rintro z x x' ⟨y, hg, hf⟩ ⟨y', hg', hf'⟩
    obtain rfl := g.singleValued hg hg'
    exact f.singleValued hf hf'
  saturated := by
    rintro n hn z ⟨x, y, hg, hf⟩
    obtain ⟨y', hg'⟩ := g.saturated n hn z ⟨y, hg⟩
    have hgScaled : (n • z, n • y') ∈ g.graph := g.graph.smul_mem n hg'
    have hy : n • y' = y := g.singleValued hgScaled hg
    have hfScaled : (n • y', x) ∈ f.graph := by rw [hy]; exact hf
    obtain ⟨x', hf'⟩ := f.saturated n hn y' ⟨x, hfScaled⟩
    exact ⟨x', y', hg', hf'⟩
  surjective := by
    intro x
    obtain ⟨y, hy⟩ := f.surjective x
    obtain ⟨z, hz⟩ := g.surjective y
    exact ⟨z, y, hz, hy⟩

/-- Composition of roofs takes the pullback, expressed as relational composition
of the graphs. Associativity is the rebracketing of the two middle witnesses. -/
instance : Category (QuillenFreeOver R) where
  Hom := Roof
  id := identity
  comp := compose
  id_comp := by
    intro X Y f
    apply Roof.ext_graph
    apply Submodule.ext
    rintro ⟨y, x⟩
    change (∃ a, (y, a) ∈ f.graph ∧ (a, x) ∈ diagonal X) ↔ (y, x) ∈ f.graph
    simp only [mem_diagonal]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
  comp_id := by
    intro X Y f
    apply Roof.ext_graph
    apply Submodule.ext
    rintro ⟨y, x⟩
    change (∃ a, (y, a) ∈ diagonal Y ∧ (a, x) ∈ f.graph) ↔ (y, x) ∈ f.graph
    simp only [mem_diagonal]
    exact ⟨fun ⟨a, e, ha⟩ => e.symm ▸ ha, fun hx => ⟨y, rfl, hx⟩⟩
  assoc := by
    intro W X Y Z f g h
    apply Roof.ext_graph
    apply Submodule.ext
    rintro ⟨z, w⟩
    change (∃ y, (z, y) ∈ h.graph ∧ ∃ x, (y, x) ∈ g.graph ∧ (x, w) ∈ f.graph) ↔
      (∃ x, (∃ y, (z, y) ∈ h.graph ∧ (y, x) ∈ g.graph) ∧ (x, w) ∈ f.graph)
    exact ⟨fun ⟨y, hy, x, hx, hw⟩ => ⟨x, ⟨y, hy, hx⟩, hw⟩,
      fun ⟨x, ⟨y, hy, hx⟩, hw⟩ => ⟨y, hy, x, hx, hw⟩⟩

@[simp]
theorem mem_id_graph (X : QuillenFreeOver R) (x y : ModuleAt X) :
    (y, x) ∈ (𝟙 X : Roof X X).graph ↔ y = x :=
  mem_diagonal X x y

theorem mem_comp_graph {X Y Z : QuillenFreeOver R} (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : ModuleAt Z) (x : ModuleAt X) :
    (z, x) ∈ (show Roof X Z from f ≫ g).graph ↔
      ∃ y, (z, y) ∈ (show Roof Y Z from g).graph ∧ (y, x) ∈ (show Roof X Y from f).graph :=
  Iff.rfl

def zeroObject : QuillenFreeOver R := ⟨0⟩

end QuillenFreeOver

/-- The positive homotopy group of the free-module roof category. For a
principal ideal domain the roofs give the Quillen exact category model. -/
abbrev FreeQuillenK (R : Type) [CommRing R] (n : ℕ) :=
  HomotopyGroup.Pi (n + 1)
    (SimplicialRealization.ClassifyingSpace (QuillenFreeOver R))
    (SimplicialRealization.classifyingVertex (QuillenFreeOver R) QuillenFreeOver.zeroObject)

#print axioms QuillenFreeOver.instCategory
#print axioms QuillenFreeOver.mem_id_graph
#print axioms QuillenFreeOver.mem_comp_graph
#print axioms FreeQuillenK

end
end K124
