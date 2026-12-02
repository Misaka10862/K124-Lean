import BuildingConePushout
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

open CategoryTheory Quillen
noncomputable section
namespace K124.RankGeometry
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
abbrev SubspaceBuilding (K V : Type u) [Field K] [AddCommGroup V] [Module K V] :=
  Building (Submodule K V)

section Orders
variable {P Q : Type u} [PartialOrder P] [BoundedOrder P] [PartialOrder Q] [BoundedOrder Q]

private def openPartIso (e : P ≃o Q) : Building P ≃o Building Q where
  toFun x := ⟨e x.val,fun h => x.property.1 (e.injective (h.trans e.map_bot.symm)),
    fun h => x.property.2 (e.injective (h.trans e.map_top.symm))⟩
  invFun x := ⟨e.symm x.val,fun h => x.property.1 (e.symm.injective (h.trans e.symm.map_bot.symm)),
    fun h => x.property.2 (e.symm.injective (h.trans e.symm.map_top.symm))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  map_rel_iff' := e.le_iff_le

private def interiorIci (l : P) :
    Building (Set.Ici l) ≃o {x : P // l < x ∧ x ≠ ⊤} where
  toFun x := ⟨x.val.val,
    lt_of_le_of_ne x.val.property (fun h => x.property.1 (Subtype.ext h.symm)),
    fun h => x.property.2 (Subtype.ext h)⟩
  invFun x := ⟨⟨x.val,x.property.1.le⟩,
    fun h => x.property.1.ne (congrArg Subtype.val h).symm,
    fun h => x.property.2 (congrArg Subtype.val h)⟩
  left_inv x := rfl
  right_inv x := rfl
  map_rel_iff' := Iff.rfl
end Orders

/-- The upper open interval above a subspace is precisely the building of its quotient space. -/
def quotientBuildingIso (l : Submodule K V) :
    SubspaceBuilding K (V ⧸ l) ≃o {U : Submodule K V // l < U ∧ U ≠ ⊤} :=
  (openPartIso l.comapMkQRelIso).trans (interiorIci l)

def hyperplaneCore (H : Submodule K V) : Set (SubspaceBuilding K V) :=
  fun U => U.val ⊓ H ≠ ⊥
def upperStar (l : SubspaceBuilding K V) : Set (SubspaceBuilding K V) := fun U => l ≤ U
def openUpperStar (l : SubspaceBuilding K V) : Set (SubspaceBuilding K V) := fun U => l < U
abbrev omitted (H : Submodule K V) := {l : SubspaceBuilding K V // l ∉ hyperplaneCore H}

private theorem core_up {H : Submodule K V} {x y : SubspaceBuilding K V}
    (h : x ≤ y) (hx : x ∈ hyperplaneCore H) : y ∈ hyperplaneCore H := by
  intro hzero
  exact hx (le_bot_iff.mp ((inf_le_inf_right H h).trans hzero.le))

private def coreCenter (H : SubspaceBuilding K V) : ↥(hyperplaneCore H.val) :=
  ⟨H,fun he => H.property.1 ((inf_idem H.val).symm.trans he)⟩

private def intersectCore (H : SubspaceBuilding K V) (U : ↥(hyperplaneCore H.val)) :
    ↥(hyperplaneCore H.val) := by
  have hn : U.val.val ⊓ H.val ≠ ⊥ := U.property
  have ht : U.val.val ⊓ H.val ≠ ⊤ := fun he =>
    H.property.2 (top_unique (he.ge.trans (inf_le_right : U.val.val ⊓ H.val ≤ H.val)))
  exact ⟨⟨_,hn,ht⟩,by change (U.val.val ⊓ H.val) ⊓ H.val ≠ ⊥; simpa only [inf_assoc,inf_idem] using hn⟩

/-- Intersecting with H gives an explicit zigzag from the identity to the
constant H on the core; the original classifying space of the core is contractible. -/
theorem hyperplaneCore_contractible (H : SubspaceBuilding K V) :
    ContractibleSpace (ClassifyingSpace ↥(hyperplaneCore H.val)) := by
  let C := ↥(hyperplaneCore H.val)
  let f : C →o C := ⟨intersectCore H, fun _ _ h => inf_le_inf_right H.val h⟩
  let a : f.monotone.functor ⟶ 𝟭 C :=
    {app x := homOfLE (show x.val.val ⊓ H.val ≤ x.val.val from inf_le_left)}
  let b : f.monotone.functor ⟶ (Functor.const C).obj (coreCenter H) :=
    {app x := homOfLE (show x.val.val ⊓ H.val ≤ H.val from inf_le_right)}
  apply (contractible_iff_id_nullhomotopic _).2
  refine ⟨classifyingSpacePoint (coreCenter H),⟨?_⟩⟩
  simpa only [classifyingSpaceMap_id,TopCat.hom_id,classifyingSpaceMap_const] using
    (classifyingSpaceNaturalTransformationHomotopy a).symm.trans (classifyingSpaceNaturalTransformationHomotopy b)

variable [FiniteDimensional K V] (H : Submodule K V) (hH : Module.finrank K (V ⧸ H) = 1)

include hH in
/-- Exactly the minimum-dimensional vertices can be absent from the core. -/
theorem omitted_isAtom (l : omitted H) : IsAtom l.val.val := by
  classical
  have hd : l.val.val ⊓ H = ⊥ := by_contra fun h => l.property h
  let f := H.mkQ.comp l.val.val.subtype
  have hi : Function.Injective f := by
    intro a b hab
    have hz : H.mkQ (a.val-b.val) = 0 := by rw [map_sub,sub_eq_zero]; exact hab
    have hm : a.val-b.val ∈ l.val.val ⊓ H :=
      ⟨l.val.val.sub_mem a.property b.property,(Submodule.Quotient.mk_eq_zero H).1 hz⟩
    rw [hd] at hm
    exact Subtype.ext (sub_eq_zero.mp hm)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  change Module.finrank K l.val.val ≤ Module.finrank K (V ⧸ H) at hle
  rw [hH] at hle
  have hne : Module.finrank K l.val.val ≠ 0 :=
    fun z => l.val.property.1 (Submodule.finrank_eq_zero.mp z)
  exact Submodule.isAtom_iff_finrank_eq_one.mpr (by omega)

include hH in
private theorem strict_above_good (l : omitted H) {U : SubspaceBuilding K V} (hu : l.val < U) :
    U ∈ hyperplaneCore H := by
  classical
  by_contra h
  have ha := omitted_isAtom H hH ⟨U,h⟩
  have he := (ha.le_iff_eq l.val.property.1).1 hu.le
  exact hu.ne (Subtype.ext he)

include hH in
/-- Each omitted line attaches its cone exactly along its open upper link. -/
theorem core_meets_star (l : omitted H) :
    onVertices (hyperplaneCore H) ⊓ onVertices (upperStar l.val) = onVertices (openUpperStar l.val) := by
  ext n x
  constructor
  · rintro ⟨hc,hs⟩ i
    change l.val < x.obj i
    refine lt_of_le_of_ne (hs i) (fun he => ?_)
    exact l.property (he.symm ▸ hc i)
  · intro h
    exact ⟨fun i => strict_above_good H hH l (h i),fun i => (show l.val < x.obj i from h i).le⟩

include hH in
/-- Distinct line cones meet only inside the contractible core. -/
theorem distinct_stars_inter_le_core {l m : omitted H} (hne : l ≠ m) :
    onVertices (upperStar l.val) ⊓ onVertices (upperStar m.val) ≤ onVertices (hyperplaneCore H) := by
  intro n x hx i
  classical
  by_contra hout
  have ha := omitted_isAtom H hH ⟨x.obj i,hout⟩
  have hl := (ha.le_iff_eq l.val.property.1).1 (hx.1 i)
  have hm := (ha.le_iff_eq m.val.property.1).1 (hx.2 i)
  exact hne (Subtype.ext (Subtype.ext (hl.trans hm.symm)))

/-- These cones and the core cover every simplex, including degenerate chains. -/
theorem core_sup_line_stars :
    onVertices (hyperplaneCore H) ⊔ (⨆ l : omitted H, onVertices (upperStar l.val)) = ⊤ := by
  classical
  apply top_unique
  intro n x _
  by_cases h : x.obj 0 ∈ hyperplaneCore H
  · exact Or.inl fun i => core_up (leOfHom (x.map (homOfLE (Fin.zero_le i)))) h
  · apply Or.inr
    rw [Subfunctor.iSup_obj]
    exact Set.mem_iUnion.mpr ⟨⟨x.obj 0,h⟩,fun i => leOfHom (x.map (homOfLE (Fin.zero_le i)))⟩

/-- Use the actual open upper link as a category, with the quotient building identified in it. -/
def quotientBuildingUpperLink (l : SubspaceBuilding K V) :
    SubspaceBuilding K (V ⧸ l.val) ≃o ↥(openUpperStar l) :=
  (quotientBuildingIso l.val).trans {
    toFun := fun x => ⟨⟨x.val,fun he => l.property.1 (le_bot_iff.mp (x.property.1.le.trans he.le)),x.property.2⟩,x.property.1⟩
    invFun := fun x => ⟨x.val.val,x.property,x.val.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }

#print axioms quotientBuildingUpperLink
#print axioms hyperplaneCore_contractible
#print axioms omitted_isAtom
#print axioms core_meets_star
#print axioms distinct_stars_inter_le_core
#print axioms core_sup_line_stars
end K124.RankGeometry
