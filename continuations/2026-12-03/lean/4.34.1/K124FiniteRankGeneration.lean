import K124RankFiltrationColimit

open CategoryTheory CategoryTheory.Limits
namespace K124.RankFiltration
open private step_zero leg_zero from K124RankFiltrationColimit
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem pi_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f g : C(X,Y)) (hf : f x = y) (hg : g x = y)
    (he : f = g) (n : ℕ) (a : HomotopyGroup.Pi (n+1) X x) :
    Quillen.piMap n f hf a = Quillen.piMap n g hg a := by subst g; rfl

theorem leg_step {i j : ℕ} (h : i ≤ j) (a : StageK i) : leg j (step h a) = leg i a := by
  let U := (SSet.toTop.map (nerves.map (homOfLE h))).hom
  let V := (SSet.toTop.map (nerveCone.ι.app j)).hom
  have hv : V.comp U = (SSet.toTop.map (nerveCone.ι.app i)).hom := by
    change (SSet.toTop.map (nerves.map (homOfLE h)) ≫ SSet.toTop.map (nerveCone.ι.app j)).hom = _
    rw [← Functor.map_comp, nerveCone.w]
  exact (Quillen.homotopyGroupMap_comp U (step_zero _) V (leg_zero _) a).symm.trans
    (pi_congr _ _ _ _ hv _ a)

theorem step_step {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) (a : StageK i) :
    step g (step h a) = step (h.trans g) a := by
  let U := (SSet.toTop.map (nerves.map (homOfLE h))).hom
  let V := (SSet.toTop.map (nerves.map (homOfLE g))).hom
  have hv : V.comp U = (SSet.toTop.map (nerves.map (homOfLE (h.trans g)))).hom := by
    change (SSet.toTop.map (nerves.map (homOfLE h)) ≫ SSet.toTop.map (nerves.map (homOfLE g))).hom = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  exact (Quillen.homotopyGroupMap_comp U (step_zero _) V (step_zero _) a).symm.trans
    (pi_congr _ _ _ _ hv _ a)

/-- A pair of actual representatives is equal precisely when a finite stage
contains both and witnesses the equality. -/
theorem equal_at_some_rank {i j : ℕ} (a : StageK i) (b : StageK j) :
    leg i a = leg j b ↔ ∃ k, ∃ (h : i ≤ k) (g : j ≤ k), step h a = step g b := by
  constructor
  · intro he
    have h := Nat.le_max_left i j
    have g := Nat.le_max_right i j
    obtain ⟨k,hk,eq⟩ := eq_eventually (step h a) (step g b) (by simpa only [leg_step] using he)
    exact ⟨k,h.trans hk,g.trans hk,by simpa only [step_step] using eq⟩
  · rintro ⟨k,h,g,he⟩
    exact (leg_step h a).symm.trans ((congrArg (leg k) he).trans (leg_step g b))

private theorem lift_finset (s : Finset StandardK) : ∃ r, ∃ t : Finset (StageK r),
    (leg r) '' (t : Set (StageK r)) = (s : Set StandardK) := by
  classical
  choose index val lift using jointly_surjective
  let r := s.sup index
  let vals (x : s) : StageK r := step (Finset.le_sup x.property) (val x.val)
  refine ⟨r,s.attach.image vals,?_⟩
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact (show leg r (vals x) = x.val from (leg_step _ _).trans (lift _)).symm ▸ x.property
  · intro hx
    exact ⟨vals ⟨x,hx⟩, Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩,
      (leg_step _ _).trans (lift _)⟩

/-- This condition contains only the actual finite-rank stages and their
transition maps. Words in one finite generating set suffice at every rank,
with equality witnessed at some finite common rank. -/
def StageGeneration : Prop :=
  ∃ r, ∃ s : Finset (StageK r), ∀ n (x : StageK n),
    ∃ y ∈ Subgroup.closure (s : Set (StageK r)), ∃ k, ∃ (hr : r ≤ k) (hn : n ≤ k),
      step hr y = step hn x

theorem standardFG_iff_stages : Group.FG StandardK ↔ StageGeneration := by
  classical
  constructor
  · intro h
    obtain ⟨s,hs⟩ := h.out
    obtain ⟨r,t,he⟩ := lift_finset s
    have hc : (Subgroup.closure (t : Set (StageK r))).map (leg r) = ⊤ := by
      rw [MonoidHom.map_closure,he,hs]
    refine ⟨r,t,?_⟩
    intro n x
    have hx : leg n x ∈ (Subgroup.closure (t : Set (StageK r))).map (leg r) := by rw [hc]; trivial
    obtain ⟨y,hy,eq⟩ := hx
    exact ⟨y,hy,(equal_at_some_rank y x).1 eq⟩
  · rintro ⟨r,s,h⟩
    apply Group.fg_iff.mpr
    refine ⟨(leg r) '' (s : Set (StageK r)), ?_, s.finite_toSet.image _⟩
    rw [← MonoidHom.map_closure]
    apply top_unique
    intro x _
    obtain ⟨n,a,rfl⟩ := jointly_surjective x
    obtain ⟨b,hb,he⟩ := h n a
    exact ⟨b,hb,(equal_at_some_rank b a).2 he⟩

open private zero_point_eq from K124OriginalGroupComparison

/-- Finite generation of the original IntegerK124 is reduced to generation
and equality entirely within the finite-rank graph filtration. -/
theorem integerK124_fg_iff_finite_stage_generation : AddGroup.FG IntegerK124 ↔ StageGeneration := by
  let e : IntegerK124 ≃+ Additive StandardK := by
    change IntegerK124 ≃+ Additive (HomotopyGroup.Pi 125 _ (Quillen.classifyingSpacePoint QuillenFreeZ.zeroObject))
    rw [← zero_point_eq]
    exact SimplicialRealization.integerK124StandardRealizationEquiv
  rw [← standardFG_iff_stages, GroupFG.iff_add_fg]
  exact ⟨fun h => AddGroup.fg_of_surjective (f := e.toAddMonoidHom) e.surjective,
    fun h => AddGroup.fg_of_surjective (f := e.symm.toAddMonoidHom) e.symm.surjective⟩

#print axioms equal_at_some_rank
#print axioms integerK124_fg_iff_finite_stage_generation
end
end K124.RankFiltration
