import SimplicialRealization

/-! Induced maps on realizations and on their based positive homotopy groups. -/

namespace K124.SimplicialRealization

open CategoryTheory Opposite
open scoped Topology Topology.Homotopy

universe u v

noncomputable section

private def realizationFun {X Y : SSet.{u}} (f : X ⟶ Y) : Space X → Space Y :=
  Quot.lift (fun ⟨n, x, t⟩ => simplex Y n (f.app (op n) x) t) (by
    intro a b h
    cases h with
    | map g x t =>
      change simplex Y _ (f.app _ (X.map g.op x)) t =
        simplex Y _ (f.app _ x) (stdSimplex.map g.toOrderHom t)
      rw [f.naturality_apply]
      exact simplex_map Y g (f.app _ x) t)

/-- A simplicial map induces a continuous map on the geometric realizations. -/
def realizationMap {X Y : SSet.{u}} (f : X ⟶ Y) : C(Space X, Space Y) where
  toFun := realizationFun f
  continuous_toFun := (continuous_iff X _).mpr (fun n x => simplex_continuous Y n (f.app (op n) x))

@[simp]
theorem realizationMap_simplex {X Y : SSet.{u}} (f : X ⟶ Y) (n : SimplexCategory)
    (x : X.obj (op n)) (t : stdSimplex ℝ (Fin (n.len + 1))) :
    realizationMap f (simplex X n x t) = simplex Y n (f.app (op n) x) t := rfl

@[simp]
theorem realizationMap_id (X : SSet.{u}) : realizationMap (𝟙 X) = ContinuousMap.id (Space X) := by
  apply ContinuousMap.ext
  intro a
  refine Quot.inductionOn a ?_
  rintro ⟨n, x, t⟩
  rfl

theorem realizationMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    realizationMap (f ≫ g) = (realizationMap g).comp (realizationMap f) := by
  apply ContinuousMap.ext
  intro a
  refine Quot.inductionOn a ?_
  rintro ⟨n, x, t⟩
  rfl

/-- The map on classifying spaces associated to a functor. -/
def classifyingMap {C₀ D₀ : Type u} [Category.{v} C₀] [Category.{v} D₀]
    (F : C₀ ⥤ D₀) : C(ClassifyingSpace C₀, ClassifyingSpace D₀) :=
  realizationMap (CategoryTheory.nerveMap F)

@[simp]
theorem classifyingMap_vertex {C₀ D₀ : Type u} [Category.{v} C₀] [Category.{v} D₀]
    (F : C₀ ⥤ D₀) (x : C₀) :
    classifyingMap F (classifyingVertex C₀ x) = classifyingVertex D₀ (F.obj x) := by
  let n := SimplexCategory.mk 0
  let t : stdSimplex ℝ (Fin (n.len + 1)) := stdSimplex.vertex (S := ℝ) 0
  exact (realizationMap_simplex (CategoryTheory.nerveMap F) n (ComposableArrows.mk₀ x) t).trans
    (congrArg (fun z : (CategoryTheory.nerve D₀).obj (op n) =>
      simplex (CategoryTheory.nerve D₀) n z t) (CategoryTheory.nerveMap_app_mk₀ F x))

section Based

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

private def mapLoop (f : C(X, Y)) (h : f x = y) (α : GenLoop N X x) : GenLoop N Y y :=
  ⟨f.comp α.val, fun t ht => (congrArg f (GenLoop.boundary α t ht)).trans h⟩

private def homotopyClass {Z : Type*} [TopologicalSpace Z] {z : Z} (α : GenLoop N Z z) :
    HomotopyGroup N Z z := Quotient.mk' α

private def mapClasses (f : C(X, Y)) (h : f x = y) : HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.map' (mapLoop f h) (by
    intro α β hab
    change GenLoop.Homotopic α β at hab
    change GenLoop.Homotopic (mapLoop f h α) (mapLoop f h β)
    obtain ⟨H⟩ := hab
    exact ⟨H.compContinuousMap f⟩)

private theorem mapLoop_transAt [DecidableEq N] (f : C(X, Y)) (h : f x = y) (i : N)
    (α β : GenLoop N X x) :
    mapLoop f h (GenLoop.transAt i α β) = GenLoop.transAt i (mapLoop f h α) (mapLoop f h β) := by
  apply GenLoop.ext
  intro t
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  change f (if _ then _ else _) = if _ then _ else _
  split_ifs <;> rfl

/-- A based continuous map induces a homomorphism on positive homotopy groups. -/
def basedHomotopyMap [DecidableEq N] [Nonempty N] (f : C(X, Y)) (h : f x = y) :
    HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := mapClasses f h
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    change (⟦mapLoop f h GenLoop.const⟧ : HomotopyGroup N Y y) = ⟦GenLoop.const⟧
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro t
    exact h
  map_mul' a b := by
    refine Quotient.inductionOn₂ a b ?_
    intro α β
    let i := Classical.arbitrary N
    change mapClasses f h (homotopyClass α * homotopyClass β) =
      homotopyClass (mapLoop f h α) * homotopyClass (mapLoop f h β)
    calc
      _ = homotopyClass (mapLoop f h (GenLoop.transAt i β α)) :=
        congrArg (mapClasses f h) (HomotopyGroup.mul_spec (i := i) (p := α) (q := β))
      _ = homotopyClass (GenLoop.transAt i (mapLoop f h β) (mapLoop f h α)) :=
        congrArg homotopyClass (mapLoop_transAt f h i β α)
      _ = _ := (HomotopyGroup.mul_spec (i := i) (p := mapLoop f h α) (q := mapLoop f h β)).symm

end Based

/-- A pointed functor induces the map on positive homotopy groups of classifying spaces. -/
def classifyingHomotopyMap {C₀ D₀ : Type u} [Category.{v} C₀] [Category.{v} D₀]
    (F : C₀ ⥤ D₀) (x : C₀) (n : ℕ) :
    HomotopyGroup.Pi (n + 1) (ClassifyingSpace C₀) (classifyingVertex C₀ x) →*
      HomotopyGroup.Pi (n + 1) (ClassifyingSpace D₀) (classifyingVertex D₀ (F.obj x)) :=
  basedHomotopyMap (classifyingMap F) (classifyingMap_vertex F x)

#print axioms realizationMap_comp
#print axioms classifyingMap_vertex
#print axioms basedHomotopyMap
#print axioms classifyingHomotopyMap

end

end K124.SimplicialRealization
