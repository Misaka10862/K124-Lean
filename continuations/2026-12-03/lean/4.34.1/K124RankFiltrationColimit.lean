import K124OriginalGroupComparison
import Quillen.Topology.FilteredRealization.FullNerveColimit
import Quillen.Topology.FilteredRealization.BasedGroups
import Mathlib.GroupTheory.Finiteness

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace K124.RankFiltration
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def AtMost (n : ℕ) : ObjectProperty QuillenFreeZ := fun X => X.rank ≤ n
abbrev stage (n : ℕ) := (AtMost n).FullSubcategory
def liftStage {n m : ℕ} (h : n ≤ m) : stage n ⥤ stage m :=
  ObjectProperty.ιOfLE (fun _ hx => hx.trans h : AtMost n ≤ AtMost m)

def diagram : ℕ ⥤ Cat.{0,0} where
  obj n := Cat.of (stage n)
  map f := (liftStage (leOfHom f)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

def cone : Cocone diagram where
  pt := Cat.of QuillenFreeZ
  ι := { app := fun n => (AtMost n).ι.toCatHom, naturality := fun _ _ _ => rfl }

local instance (n : ℕ) : (Quillen.FilteredNerveColimit.leg diagram cone n).Full :=
  inferInstanceAs (AtMost n).ι.Full
local instance (n : ℕ) : (Quillen.FilteredNerveColimit.leg diagram cone n).Faithful :=
  inferInstanceAs (AtMost n).ι.Faithful

abbrev nerves := diagram ⋙ CategoryTheory.nerveFunctor
abbrev nerveCone := CategoryTheory.nerveFunctor.mapCocone cone

def nerveColimit : IsColimit nerveCone :=
  Quillen.FilteredNerveColimit.nerveCoconeIsColimitOfFullOfInjective diagram cone
    (fun X => ⟨X.rank,⟨X,le_rfl⟩,rfl⟩)
    (fun n x y h => by cases x; cases y; cases h; rfl)

private abbrev vertex (n : ℕ) : stage n := ⟨QuillenFreeZ.zeroObject,Nat.zero_le _⟩
private abbrev stagePoint (n : ℕ) := Quillen.classifyingSpacePoint (vertex n)
private abbrev wholePoint := Quillen.classifyingSpacePoint QuillenFreeZ.zeroObject

private theorem step_zero {n m : ℕ} (f : n ⟶ m) :
    SSet.toTop.map (nerves.map f) (stagePoint n) = stagePoint m :=
  Quillen.classifyingSpaceMap_point (liftStage (leOfHom f)) (vertex n)

private theorem leg_zero (n : ℕ) :
    SSet.toTop.map (nerveCone.ι.app n) (stagePoint n) = wholePoint :=
  Quillen.classifyingSpaceMap_point (AtMost n).ι (vertex n)

abbrev StageK (n : ℕ) := HomotopyGroup.Pi 125 (Quillen.ClassifyingSpace (stage n)) (stagePoint n)
abbrev StandardK := HomotopyGroup.Pi 125 (Quillen.ClassifyingSpace QuillenFreeZ) wholePoint

def step {n m : ℕ} (h : n ≤ m) : StageK n →* StageK m :=
  Quillen.piMap 124 (SSet.toTop.map (nerves.map (homOfLE h))).hom (step_zero _)
def leg (n : ℕ) : StageK n →* StandardK :=
  Quillen.piMap 124 (SSet.toTop.map (nerveCone.ι.app n)).hom (leg_zero n)

theorem jointly_surjective (x : StandardK) : ∃ n, ∃ a : StageK n, leg n a = x :=
  Quillen.FilteredRealization.piMap_jointlySurjective nerves nerveCone nerveColimit stagePoint
    wholePoint (fun f => step_zero f) leg_zero 124 x

theorem eq_eventually {n : ℕ} (a b : StageK n) (h : leg n a = leg n b) :
    ∃ (m : ℕ) (hn : n ≤ m), step hn a = step hn b := by
  obtain ⟨m,f,he⟩ := Quillen.FilteredRealization.piMap_eq_eventually nerves nerveCone nerveColimit
    stagePoint wholePoint (fun k => step_zero k) leg_zero n 124 a b h
  exact ⟨m,leOfHom f,he⟩

#print axioms nerveColimit
#print axioms jointly_surjective
#print axioms eq_eventually
end
end K124.RankFiltration
