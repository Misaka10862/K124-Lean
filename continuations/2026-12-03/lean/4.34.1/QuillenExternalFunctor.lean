import QuillenExternalGraphRealization
open CategoryTheory CategoryTheory.ExactCategory CategoryTheory.Limits
namespace K124.ExternalQuillen
open QuillenFreeZ Quillen.FiniteProjectiveModule
noncomputable section

private abbrev R₁ : FP := ⟨ModuleCat.of ℤ ℤ, inferInstance, inferInstance⟩
private abbrev testVector (B : FP) (b : B.obj) : R₁ ⟶ B :=
  (property ℤ).homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ B.obj b))

private theorem pullback_points {B C D : FP} {r : B ⟶ D} {l : C ⟶ D} [HasPullback r l]
    (b : B.obj) (c : C.obj) (he : r.hom b = l.hom c) :
    ∃ z : (pullback r l).obj, (pullback.fst r l).hom z = b ∧ (pullback.snd r l).hom z = c := by
  have hw : testVector B b ≫ r = testVector C c ≫ l := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change r.hom.hom (LinearMap.toSpanSingleton ℤ B.obj b 1) =
      l.hom.hom (LinearMap.toSpanSingleton ℤ C.obj c 1)
    simpa only [LinearMap.toSpanSingleton_apply_one] using he
  let v := pullback.lift (testVector B b) (testVector C c) hw
  refine ⟨v.hom (1 : ℤ), ?_, ?_⟩
  · have h : v ≫ pullback.fst r l = testVector B b := pullback.lift_fst ..
    exact (DFunLike.congr_fun (congrArg (fun f => f.hom.hom) h) 1).trans
      (LinearMap.toSpanSingleton_apply_one ℤ _ _)
  · have h : v ≫ pullback.snd r l = testVector C c := pullback.lift_snd ..
    exact (DFunLike.congr_fun (congrArg (fun f => f.hom.hom) h) 1).trans
      (LinearMap.toSpanSingleton_apply_one ℤ _ _)

private theorem roof_ext {X Y : QuillenFreeZ} {u v : X ⟶ Y} (he : u.graph=v.graph) : u=v := by
  cases u; cases v; cases he; rfl

theorem qHomToRoof_id (X : QuillenFreeZ) : qHomToRoof (X := X) (𝟙 (qobj X)) = 𝟙 X := by
  apply roof_ext
  ext ⟨y,x⟩
  change (y,x) ∈ (spanRoof (Span.id (coord X))).graph ↔ y-x=0
  rw [mem_spanRoof,sub_eq_zero]
  change (∃ a : ModuleAt X, a=y ∧ a=x) ↔ y=x
  exact ⟨fun ⟨_,h₁,h₂⟩ => h₁.symm.trans h₂, fun h => ⟨y,rfl,h⟩⟩

theorem qHomToRoof_comp {X Y Z : QuillenFreeZ} (f : qobj X ⟶ qobj Y) (g : qobj Y ⟶ qobj Z) :
    qHomToRoof (X := X) (Y := Z) (f ≫ g) =
      (qHomToRoof (Y := Y) f ≫ qHomToRoof (X := Y) g : X ⟶ Z) := by
  obtain ⟨s⟩ := f
  obtain ⟨t⟩ := g
  apply roof_ext
  ext ⟨z,x⟩
  change (z,x) ∈ (spanRoof (Span.comp s t)).graph ↔
    ∃ y, (z,y) ∈ (spanRoof t).graph ∧ (y,x) ∈ (spanRoof s).graph
  rw [mem_spanRoof]
  constructor
  · rintro ⟨a,ha,hb⟩
    let S := (pullback.fst s.r t.l).hom a
    let T := (pullback.snd s.r t.l).hom a
    have hw : s.r.hom S = t.l.hom T :=
      DFunLike.congr_fun (congrArg (fun v => v.hom.hom) (pullback.condition (f := s.r) (g := t.l))) a
    exact ⟨s.r.hom S,(mem_spanRoof t _ _).2 ⟨T,ha,hw.symm⟩, (mem_spanRoof s _ _).2 ⟨S,rfl,hb⟩⟩
  · rintro ⟨y,ht,hs⟩
    obtain ⟨b,rfl,hb⟩ := (mem_spanRoof t _ _).1 ht
    obtain ⟨a,ha,rfl⟩ := (mem_spanRoof s _ _).1 hs
    let : HasPullback t.l s.r := E.deflation.hasPullback s.r t.wl
    let pb : HasPullback s.r t.l := hasPullback_symmetry t.l s.r
    obtain ⟨v,hv,hv'⟩ := @pullback_points s.apex t.apex (coord Y) s.r t.l pb a b (ha.trans hb.symm)
    exact ⟨v,congrArg t.r.hom hv',congrArg s.l.hom hv⟩

/-- The coordinate-skeleton embedding into the external, original Q-category. -/
def graphToOriginalQ : QuillenFreeZ ⥤ E.QCategory where
  obj := qobj
  map {X Y} f := (originalHomEquiv X Y).symm f
  map_id X := (originalHomEquiv X X).injective ((originalHomEquiv X X).apply_symm_apply _ |>.trans
    (qHomToRoof_id X).symm)
  map_comp {X Y Z} f g := by
    apply (originalHomEquiv X Z).injective
    rw [Equiv.apply_symm_apply]
    change _ = qHomToRoof ((originalHomEquiv X Y).symm f ≫ (originalHomEquiv Y Z).symm g)
    rw [qHomToRoof_comp]
    change _ = (originalHomEquiv X Y) ((originalHomEquiv X Y).symm f) ≫
      (originalHomEquiv Y Z) ((originalHomEquiv Y Z).symm g)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def graphToOriginalQ_fullyFaithful : graphToOriginalQ.FullyFaithful where
  preimage {X Y} f := originalHomEquiv X Y f
  map_preimage {X Y} f := (originalHomEquiv X Y).symm_apply_apply f
  preimage_map {X Y} f := (originalHomEquiv X Y).apply_symm_apply f

#print axioms qHomToRoof_comp
#print axioms graphToOriginalQ_fullyFaithful
end
end K124.ExternalQuillen
