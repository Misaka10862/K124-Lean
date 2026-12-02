import Mathlib.Order.Interval.Basic
import Quillen.CategoryTheory.TheoremA.ContractibleComma
import Quillen.Topology.ClassifyingSpace.Equivalence

open CategoryTheory Quillen
noncomputable section
namespace K124.RankGeometry
universe u

/-- The non-Hausdorff suspension poset: two incomparable cone vertices above a common base. -/
inductive TwinCone (B : Type u)
  | base (b : B)
  | apex (side : Bool)

namespace TwinCone
variable {B : Type u} [PartialOrder B]
private def rel : TwinCone B → TwinCone B → Prop
  | .base x, .base y => x ≤ y
  | .base _, .apex _ => True
  | .apex _, .base _ => False
  | .apex i, .apex j => i = j

instance : PartialOrder (TwinCone B) where
  le := rel
  le_refl x := by cases x <;> simp [rel]
  le_trans x y z h k := by
    cases x <;> cases y <;> cases z <;> simp only [rel] at * <;> first
      | exact le_trans h k | exact h.trans k | trivial | contradiction
  le_antisymm x y h k := by
    cases x <;> cases y <;> simp only [rel] at * <;> first
      | exact congrArg _ (le_antisymm h k) | exact congrArg _ h | contradiction

@[simp] theorem base_le_base (x y : B) : base x ≤ base y ↔ x ≤ y := Iff.rfl
@[simp] theorem base_le_apex (x : B) (s : Bool) : base x ≤ apex s := trivial
@[simp] theorem not_apex_le_base (x : B) (s : Bool) : ¬ apex s ≤ base x := id
@[simp] theorem apex_le_apex (s t : Bool) : (apex s : TwinCone B) ≤ apex t ↔ s = t := Iff.rfl
end TwinCone

variable (A : Type u) [PartialOrder A] [BoundedOrder A]
abbrev ProperIntervals := { I : NonemptyInterval A // I ≠ ⊤ }
abbrev Building := { U : A // U ≠ ⊥ ∧ U ≠ ⊤ }

variable {A}
private theorem not_both (x : ProperIntervals A) (h : x.val.fst = ⊥) (k : x.val.snd = ⊤) : False :=
  x.property (NonemptyInterval.toProd_injective (Prod.ext h k))

private def byLower (l u : A) (h : l ≤ u) (n : l ≠ ⊥) : ProperIntervals A :=
  ⟨⟨⟨l,u⟩,h⟩, fun e => n (congrArg (fun z : NonemptyInterval A => z.fst) e)⟩
private def byUpper (l u : A) (h : l ≤ u) (n : u ≠ ⊤) : ProperIntervals A :=
  ⟨⟨⟨l,u⟩,h⟩, fun e => n (congrArg (fun z : NonemptyInterval A => z.snd) e)⟩

private def classify (I : ProperIntervals A) : TwinCone (Building A) := by
  classical
  exact if h : I.val.fst = ⊥ then .apex false
    else if k : I.val.snd = ⊤ then .apex true
    else .base ⟨I.val.snd,fun e => h (le_bot_iff.mp (e ▸ I.val.fst_le_snd)),k⟩

private theorem classify_le_false (I : ProperIntervals A) :
    classify I ≤ .apex false ↔ I.val.snd ≠ ⊤ := by
  classical
  by_cases l : I.val.fst = ⊥
  · have k : I.val.snd ≠ ⊤ := not_both I l
    simp [classify,l,k]
  · by_cases h : I.val.snd = ⊤ <;> simp [classify,l,h]

private theorem classify_le_true (I : ProperIntervals A) :
    classify I ≤ .apex true ↔ I.val.fst ≠ ⊥ := by
  classical
  by_cases l : I.val.fst = ⊥
  · simp [classify,l]
  · by_cases h : I.val.snd = ⊤ <;> simp [classify,l,h]

private theorem classify_le_base (I : ProperIntervals A) (b : Building A) :
    classify I ≤ .base b ↔ I.val.fst ≠ ⊥ ∧ I.val.snd ≤ b.val := by
  classical
  by_cases l : I.val.fst = ⊥
  · simp [classify,l]
  · by_cases h : I.val.snd = ⊤
    · simp [classify,l,h,b.property.2]
    · simp only [classify, dif_neg l, dif_neg h, TwinCone.base_le_base, ne_eq, l, not_false_eq_true, true_and]
      rfl

/-- Collapse intervals touching an endpoint to the corresponding apex;
send an interior interval to its upper endpoint in the building. -/
def suspensionMap : ProperIntervals A →o TwinCone (Building A) where
  toFun := classify
  monotone' := by
    intro x y h
    have hle : y.val.fst ≤ x.val.fst ∧ x.val.snd ≤ y.val.snd := h
    classical
    by_cases l : y.val.fst = ⊥
    · have n : x.val.snd ≠ ⊤ := fun e => not_both y l (top_unique (e ▸ hle.2))
      simpa only [classify, dif_pos l] using (classify_le_false x).2 n
    · by_cases k : y.val.snd = ⊤
      · have n : x.val.fst ≠ ⊥ := fun e => l (le_bot_iff.mp (e ▸ hle.1))
        simpa only [classify, dif_neg l, dif_pos k] using (classify_le_true x).2 n
      · let b : Building A := ⟨y.val.snd,fun e => l (le_bot_iff.mp (e ▸ y.val.fst_le_snd)),k⟩
        have n : x.val.fst ≠ ⊥ := fun e => l (le_bot_iff.mp (e ▸ hle.1))
        simpa only [classify, dif_neg l, dif_neg k] using (classify_le_base x b).2 ⟨n,hle.2⟩

section General
variable {U V : Type u} [PartialOrder U] [PartialOrder V]
/-- Data for a cone contraction in the lower fiber of a poset map. -/
private structure Hull (f : U →o V) (v : V) where
  center : U
  hc : f center ≤ v
  lift (x : U) (hx : f x ≤ v) : U
  hLift (x : U) (hx : f x ≤ v) : f (lift x hx) ≤ v
  mono {x y : U} (hx : f x ≤ v) (hy : f y ≤ v) : x ≤ y → lift x hx ≤ lift y hy
  fromId (x : U) (hx : f x ≤ v) : x ≤ lift x hx
  fromCenter (x : U) (hx : f x ≤ v) : center ≤ lift x hx

private theorem Hull.contractible {f : U →o V} {v : V} (h : Hull f v) :
    ContractibleSpace (ClassifyingSpace (CostructuredArrow f.monotone.functor v)) := by
  let C := CostructuredArrow f.monotone.functor v
  let pt : C := CostructuredArrow.mk (Y := h.center) (homOfLE h.hc)
  have thin {x y : C} (g k : x ⟶ y) : g = k :=
    CostructuredArrow.hom_ext g k (Subsingleton.elim _ _)
  let R : C ⥤ C :=
    { obj x := CostructuredArrow.mk (Y := h.lift x.left (leOfHom x.hom))
          (homOfLE (h.hLift x.left (leOfHom x.hom)))
      map g := CostructuredArrow.homMk (homOfLE (h.mono _ _ (leOfHom g.left))) (Subsingleton.elim _ _)
      map_id _ := thin _ _
      map_comp _ _ := thin _ _ }
  let a : 𝟭 C ⟶ R :=
    { app x := CostructuredArrow.homMk (homOfLE (h.fromId x.left (leOfHom x.hom))) (Subsingleton.elim _ _)
      naturality _ _ _ := thin _ _ }
  let b : (Functor.const C).obj pt ⟶ R :=
    { app x := CostructuredArrow.homMk (homOfLE (h.fromCenter x.left (leOfHom x.hom))) (Subsingleton.elim _ _)
      naturality _ _ _ := thin _ _ }
  apply (contractible_iff_id_nullhomotopic _).2
  refine ⟨classifyingSpacePoint pt, ⟨?_⟩⟩
  simpa only [classifyingSpaceMap_id,TopCat.hom_id,classifyingSpaceMap_const] using
    (classifyingSpaceNaturalTransformationHomotopy a).trans (classifyingSpaceNaturalTransformationHomotopy b).symm
end General

private def lowerHull [Nontrivial A] : Hull (suspensionMap (A := A)) (.apex false) where
  center := byUpper ⊥ ⊥ le_rfl bot_ne_top
  hc := (classify_le_false _).2 bot_ne_top
  lift x hx := byUpper ⊥ x.val.snd bot_le ((classify_le_false x).1 hx)
  hLift x hx := (classify_le_false _).2 ((classify_le_false x).1 hx)
  mono _ _ h := ⟨le_rfl,h.2⟩
  fromId x _ := ⟨bot_le,le_rfl⟩
  fromCenter x _ := ⟨le_rfl,bot_le⟩

private def upperHull [Nontrivial A] : Hull (suspensionMap (A := A)) (.apex true) where
  center := byLower ⊤ ⊤ le_rfl top_ne_bot
  hc := (classify_le_true _).2 top_ne_bot
  lift x hx := byLower x.val.fst ⊤ le_top ((classify_le_true x).1 hx)
  hLift x hx := (classify_le_true _).2 ((classify_le_true x).1 hx)
  mono _ _ h := ⟨h.1,le_rfl⟩
  fromId x _ := ⟨le_rfl,le_top⟩
  fromCenter x _ := ⟨le_top,le_rfl⟩

private def middleHull (b : Building A) : Hull (suspensionMap (A := A)) (.base b) where
  center := byLower b.val b.val le_rfl b.property.1
  hc := (classify_le_base _ b).2 ⟨b.property.1,le_rfl⟩
  lift x hx := byLower x.val.fst b.val (x.val.fst_le_snd.trans ((classify_le_base x b).1 hx).2)
    ((classify_le_base x b).1 hx).1
  hLift x hx := (classify_le_base _ b).2 ⟨((classify_le_base x b).1 hx).1,le_rfl⟩
  mono _ _ h := ⟨h.1,le_rfl⟩
  fromId x hx := ⟨le_rfl,((classify_le_base x b).1 hx).2⟩
  fromCenter x hx := ⟨x.val.fst_le_snd.trans ((classify_le_base x b).1 hx).2,le_rfl⟩

/-- Quillen's interval-to-suspended-building comparison on actual classifying spaces. -/
def intervalSuspensionEquiv [Nontrivial A] :
    ContinuousMap.HomotopyEquiv (ClassifyingSpace (ProperIntervals A))
      (ClassifyingSpace (TwinCone (Building A))) :=
  TheoremA.contractibleCommaClassifyingHomotopyEquiv suspensionMap.monotone.functor (fun v =>
    match v with
    | .base b => (middleHull b).contractible
    | .apex false => (lowerHull (A := A)).contractible
    | .apex true => (upperHull (A := A)).contractible)

#print axioms intervalSuspensionEquiv
end K124.RankGeometry
