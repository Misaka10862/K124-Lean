import IntervalSuspension
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

open CategoryTheory CategoryTheory.Limits Opposite Quillen
open scoped Simplicial
noncomputable section
namespace K124.RankGeometry
universe u
variable {B : Type u} [PartialOrder B]

/-- Full simplicial subcomplex on a chosen collection of vertices of an order complex. -/
def onVertices {P : Type u} [PartialOrder P] (s : Set P) : (nerve P).Subcomplex where
  obj n := {x | ∀ i, x.obj i ∈ s}
  map f := fun _ hx j => hx (f.unop.toOrderHom j)

/-- Restricting every vertex identifies this full subcomplex with the nerve of the
actual subposet on those vertices. -/
def onVerticesIso {P : Type u} [PartialOrder P] (s : Set P) : (onVertices s).toSSet ≅ nerve s where
  hom := { app n := ↾fun a => {
                obj i := ⟨a.val.obj i,a.property i⟩
                map f := homOfLE (leOfHom (a.val.map f)) }
           naturality _ _ _ := by ext a i; rfl }
  inv := { app n := ↾fun x => ⟨{ obj i := (x.obj i).val
                                 map f := homOfLE (leOfHom (x.map f)) }, fun i => (x.obj i).property⟩
           naturality _ _ _ := by ext a i; rfl }
  hom_inv_id := by ext n a i; rfl
  inv_hom_id := by ext n a i; rfl

def side (b : Bool) : Set (TwinCone B) := fun x => match x with
  | .base _ => True
  | .apex t => t = b

def equator : Set (TwinCone B) := fun x => match x with
  | .base _ => True
  | .apex _ => False

private theorem side_down {x y : TwinCone B} {b : Bool} (h : x ≤ y) (hy : y ∈ side b) : x ∈ side b := by
  cases x with
  | base => trivial
  | apex s =>
    cases y with
    | base w => exact (TwinCone.not_apex_le_base w s h).elim
    | apex t => exact ((TwinCone.apex_le_apex s t).1 h).trans hy

private theorem equator_iff (x : TwinCone B) : x ∈ equator ↔ x ∈ side false ∧ x ∈ side true := by
  cases x with
  | base => exact ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  | apex b =>
    change False ↔ b = false ∧ b = true
    cases b <;> simp

/-- Every chain stays in one of the two cones because its last vertex determines
a cone which contains all preceding vertices. -/
theorem cones_bicartesian :
    SSet.Subcomplex.BicartSq (onVertices (equator (B := B))) (onVertices (side false))
      (onVertices (side true)) ⊤ where
  sup_eq := by
    apply top_unique
    intro n x _
    let i := Fin.last n.unop.len
    obtain ⟨b,hb⟩ : ∃ b, x.obj i ∈ side b := by
      cases h : x.obj i with
      | base y => exact ⟨false,trivial⟩
      | apex t => exact ⟨t,rfl⟩
    have h (j : Fin (n.unop.len + 1)) : x.obj j ∈ side b :=
      side_down (leOfHom (x.map (homOfLE (Fin.le_last j)))) hb
    cases b
    · exact Or.inl h
    · exact Or.inr h
  inf_eq := by
    ext n x
    change ( (∀ i, x.obj i ∈ side false) ∧ (∀ i, x.obj i ∈ side true)) ↔ _
    constructor
    · rintro ⟨hl,hr⟩ i
      exact (equator_iff _).2 ⟨hl i,hr i⟩
    · intro he
      exact ⟨fun i => ((equator_iff _).1 (he i)).1,fun i => ((equator_iff _).1 (he i)).2⟩

/-- The pushout square of simplicial sets remains a pushout of topological spaces
after geometric realization. -/
theorem realized_cones_pushout :
    let sq := cones_bicartesian (B := B)
    IsPushout (SSet.toTop.map (SSet.Subcomplex.homOfLE sq.le₁₂))
      (SSet.toTop.map (SSet.Subcomplex.homOfLE sq.le₁₃))
      (SSet.toTop.map (SSet.Subcomplex.homOfLE sq.le₂₄))
      (SSet.toTop.map (SSet.Subcomplex.homOfLE sq.le₃₄)) :=
  (SSet.Subcomplex.BicartSq.isPushout (cones_bicartesian (B := B))).map SSet.toTop

def sideTop (b : Bool) : ↥(side (B := B) b) := ⟨.apex b,rfl⟩

theorem side_contractible (b : Bool) : ContractibleSpace (ClassifyingSpace ↥(side (B := B) b)) := by
  let : OrderTop ↥(side (B := B) b) := { top := sideTop b
                                         le_top := fun x => by
                                           obtain ⟨x,h⟩ := x
                                           cases x with
                                           | base => exact trivial
                                           | apex s => exact h }
  exact classifyingSpace_contractible_of_isTerminal (c := (⊤ : ↥(side (B := B) b))) (Preorder.isTerminalTop _)

/-- The overlap retains exactly the original base poset. -/
def equatorOrderIso : B ≃o ↥(equator (B := B)) where
  toFun b := ⟨.base b,trivial⟩
  invFun := fun x => match x with
    | ⟨.base b,_⟩ => b
    | ⟨.apex _,h⟩ => False.elim h
  left_inv _ := rfl
  right_inv := fun x => by
    rcases x with ⟨x,h⟩
    cases x with
    | base => rfl
    | apex => exact False.elim h
  map_rel_iff' := Iff.rfl

#print axioms cones_bicartesian
#print axioms realized_cones_pushout
#print axioms side_contractible
#print axioms equatorOrderIso
end K124.RankGeometry
