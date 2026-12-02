import QuillenPIDSplitRoofs
import Quillen.KTheory.Basic
import Quillen.Aglib.Algebra.Category.ModuleCat.FiniteProjective
import Quillen.Topology.ClassifyingSpace.PointedFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
open CategoryTheory CategoryTheory.ExactCategory CategoryTheory.Limits
namespace K124.PIDExternal
open QuillenFreeOver Quillen.FiniteProjectiveModule
noncomputable section
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]


abbrev FP (R : Type) [CommRing R] := Quillen.FiniteProjectiveModule.Category.{0,0} R
abbrev E (R : Type) [CommRing R] := Quillen.FiniteProjectiveModule.exactStructure.{0,0} R
abbrev coord (X : QuillenFreeOver R) : (FP R) :=
  ⟨ModuleCat.of R (ModuleAt X), inferInstance, inferInstance⟩
abbrev qobj (X : QuillenFreeOver R) : (E R).QCategory := Quillen.Q.of (E R).deflation (E R).inflation (coord X)
abbrev QSpan (X Y : QuillenFreeOver R) := Span (E R).deflation (E R).inflation (coord X) (coord Y)

private theorem defl_surj {B A : (FP R)} (p : B ⟶ A) (hp : (E R).deflation p) :
    Function.Surjective p.hom.hom := by
  obtain ⟨U,i,h,hs⟩ := hp
  let S := ShortComplex.mk i p h
  let split := splittingOfConflation R S hs
  intro x
  exact ⟨split.s.hom x, DFunLike.congr_fun (congrArg (fun f => f.hom.hom) split.s_g) x⟩

private def infl_retr {B A : (FP R)} (i : B ⟶ A) (hi : (E R).inflation i) :
    { r : A.obj →ₗ[R] B.obj // ∀ x, r (i.hom x) = x } := by
  let p := hi.choose_spec.choose
  let h := hi.choose_spec.choose_spec.choose
  let S := ShortComplex.mk i p h
  let split := splittingOfConflation R S hi.choose_spec.choose_spec.choose_spec
  exact ⟨split.r.hom.hom, fun x => DFunLike.congr_fun (congrArg (fun f => f.hom.hom) split.f_r) x⟩

/-- Image of the standard pair of legs in Y × X, on actual admissible spans. -/
def spanRoof {X Y : QuillenFreeOver R} (s : QSpan X Y) : X ⟶ Y where
  graph := (s.r.hom.hom.prod s.l.hom.hom).range
  singleValued := by
    rintro y x x' ⟨a,ha⟩ ⟨b,hb⟩
    obtain ⟨r,hr⟩ := infl_retr s.r s.wr
    have d : a = b := (Function.LeftInverse.injective hr)
      ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
    exact (congrArg Prod.snd ha).symm.trans ((congrArg s.l.hom d).trans (congrArg Prod.snd hb))
  saturated := by
    rintro n hn y ⟨x,a,ha⟩
    obtain ⟨r,hr⟩ := infl_retr s.r s.wr
    have hv : s.r.hom a = n • y := congrArg Prod.fst ha
    have hy : s.r.hom (r y) = y := by
      apply smul_right_injective _ hn
      change n • s.r.hom.hom (r y) = n • y
      calc
        _ = s.r.hom.hom (r (n • y)) := by rw [r.map_smul, s.r.hom.hom.map_smul]
        _ = s.r.hom.hom a := congrArg s.r.hom.hom ((congrArg r hv).symm.trans (hr a))
        _ = _ := hv
    exact ⟨s.l.hom (r y),r y,Prod.ext hy rfl⟩
  surjective := by
    intro x
    obtain ⟨a,ha⟩ := defl_surj s.l s.wl x
    exact ⟨s.r.hom a,a,Prod.ext rfl ha⟩

theorem mem_spanRoof {X Y : QuillenFreeOver R} (s : QSpan X Y) (y : ModuleAt Y) (x : ModuleAt X) :
    (y,x) ∈ (spanRoof s).graph ↔ ∃ a : s.apex.obj, s.r.hom a = y ∧ s.l.hom a = x := by
  change (∃ a : s.apex.obj, (s.r.hom a,s.l.hom a) = (y,x)) ↔ _
  simp only [Prod.mk.injEq]

private def isoImage {X Y : QuillenFreeOver R} (s : QSpan X Y) :
    s.apex.obj ≃ₗ[R] (spanRoof s).graph := by
  let pair := s.r.hom.hom.prod s.l.hom.hom
  refine LinearEquiv.ofBijective pair.rangeRestrict ⟨?_,fun ⟨y,a,ha⟩ => ⟨a,Subtype.ext ha⟩⟩
  intro a b h
  obtain ⟨r,hr⟩ := infl_retr s.r s.wr
  apply (Function.LeftInverse.injective hr)
  exact congrArg (fun x : pair.range => x.val.1) h

private theorem isoImage_val {X Y : QuillenFreeOver R} (s : QSpan X Y) (x : s.apex.obj) :
    (isoImage s x).val = (s.r.hom x,s.l.hom x) := rfl

private theorem ext_roof {X Y : QuillenFreeOver R} {f g : X ⟶ Y} (h : f.graph=g.graph) : f=g := by
  cases f; cases g; cases h; rfl

theorem sameRoof_iff_sameQHom {X Y : QuillenFreeOver R} (s t : QSpan X Y) :
    spanRoof s = spanRoof t ↔ Quillen.Q.mkHom (E R).deflation (E R).inflation s =
      Quillen.Q.mkHom (E R).deflation (E R).inflation t := by
  rw [Quillen.Q.mkHom_eq_iff_apexIso]
  constructor
  · intro he
    have hg := congrArg (fun r : X ⟶ Y => r.graph) he
    let u := (isoImage s).trans ((LinearEquiv.ofEq _ _ hg).trans (isoImage t).symm)
    have hu (x : s.apex.obj) : (t.r.hom (u x),t.l.hom (u x)) = (s.r.hom x,s.l.hom x) := by
      change ((isoImage t) (u x)).val = _
      change ((isoImage t) ((isoImage t).symm ((LinearEquiv.ofEq _ _ hg) (isoImage s x)))).val = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    let e : s.apex ≅ t.apex := (property R).isoMk u.toModuleIso
    refine ⟨e, ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ ?_⟩
    · ext x
      exact congrFun (congrArg Prod.snd (hu x)) _
    · ext x
      exact congrFun (congrArg Prod.fst (hu x)) _
  · rintro ⟨e,hl,hr⟩
    apply ext_roof
    ext ⟨y,x⟩
    rw [mem_spanRoof,mem_spanRoof]
    have l (a : s.apex.obj) : t.l.hom (e.hom.hom a) = s.l.hom a :=
      DFunLike.congr_fun (congrArg (fun f => f.hom.hom) hl) a
    have r (a : s.apex.obj) : t.r.hom (e.hom.hom a) = s.r.hom a :=
      DFunLike.congr_fun (congrArg (fun f => f.hom.hom) hr) a
    constructor
    · rintro ⟨a,rfl,rfl⟩; exact ⟨e.hom.hom a,r a,l a⟩
    · rintro ⟨b,rfl,rfl⟩
      have idb : e.hom.hom (e.inv.hom b) = b :=
        DFunLike.congr_fun (congrArg (fun f => f.hom.hom) e.inv_hom_id) b
      exact ⟨e.inv.hom b,(r _).symm.trans (congrArg t.r.hom idb),
        (l _).symm.trans (congrArg t.l.hom idb)⟩

/-- The actual quotient of admissible spans injects into the handoff's graph roofs. -/
def qHomToRoof {X Y : QuillenFreeOver R} : (qobj X ⟶ qobj Y) ↪ (X ⟶ Y) where
  toFun := Quotient.lift spanRoof (fun s t h => (sameRoof_iff_sameQHom s t).2 (Quotient.sound h))
  inj' := by
    rintro ⟨s⟩ ⟨t⟩ h
    exact (sameRoof_iff_sameQHom s t).1 h

#print axioms sameRoof_iff_sameQHom
#print axioms qHomToRoof



private abbrev fpObj (V : Type) [AddCommGroup V] [Module R V] [Module.Finite R V]
    [Module.Projective R V] : (FP R) := ⟨ModuleCat.of R V, inferInstance, inferInstance⟩
private abbrev fpHom {A B : (FP R)} (l : A.obj →ₗ[R] B.obj) : A ⟶ B :=
  (property R).homMk (ModuleCat.ofHom l)

/-- The quotient map from the admissible integral sublattice of a graph roof
is an actual deflation in the finite projective exact structure. -/
theorem deflation_of_surj {X Y : QuillenFreeOver R} (S : Submodule R (ModuleAt Y))
    (p : S →ₗ[R] ModuleAt X) (hp : Function.Surjective p) :
    (E R).deflation (fpHom (A := (fpObj (R := R)) S) (B := coord X) p) := by
  let K := LinearMap.ker p
  let : Module.IsTorsionFree R K := (S.injective_subtype.comp K.injective_subtype).moduleIsTorsionFree
    (S.subtype.comp K.subtype) (S.subtype.comp K.subtype).map_smul
  let : Module.Free R K := Module.free_of_finite_type_torsion_free' (R := R) (M := K)
  let C := (fpObj (R := R)) K
  let i : C ⟶ (fpObj (R := R)) S := fpHom K.subtype
  let π : (fpObj (R := R)) S ⟶ coord X := fpHom p
  have hz : i ≫ π = 0 := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact x.property
  let T := ShortComplex.mk i π hz
  refine ⟨C,i,hz,?_⟩
  change (T.map (property R).ι).ShortExact
  apply ShortComplex.ShortExact.mk'
  · apply ((T.map (property R).ι).moduleCat_exact_iff_range_eq_ker).2
    exact Submodule.range_subtype K
  · exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).2 hp

private theorem inclusionInflation {Y : QuillenFreeOver R} (S : Submodule R (ModuleAt Y))
    (hs : ∀ n : R, n ≠ 0 → ∀ y, n • y ∈ S → y ∈ S) :
    (E R).inflation (fpHom (A := (fpObj (R := R)) S) (B := coord Y) S.subtype) := by
  let Q := ModuleAt Y ⧸ S
  let : Module.IsTorsionFree R Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro n x hx
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      obtain ⟨y,rfl⟩ := S.mkQ_surjective x
      change n • (Submodule.Quotient.mk y : ModuleAt Y ⧸ S) = 0 at hx
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
      exact (Submodule.Quotient.mk_eq_zero S).2 (hs n hn y hx)
  let C := (fpObj (R := R)) Q
  let i : (fpObj (R := R)) S ⟶ coord Y := fpHom S.subtype
  let q : coord Y ⟶ C := fpHom S.mkQ
  have hz : i ≫ q = 0 := by
    apply ObjectProperty.hom_ext
    ext x
    exact (Submodule.Quotient.mk_eq_zero S).2 x.property
  let T := ShortComplex.mk i q hz
  refine ⟨C,q,hz,?_⟩
  change (T.map (property R).ι).ShortExact
  apply ShortComplex.ShortExact.mk'
  · apply ((T.map (property R).ι).moduleCat_exact_iff_range_eq_ker).2
    change S.subtype.range = S.mkQ.ker
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  · exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).2 S.mkQ_surjective

theorem qHomToRoof_surjective (X Y : QuillenFreeOver R) :
    Function.Surjective (qHomToRoof (X := X) (Y := Y)) := by
  intro f
  obtain ⟨S,p,hsp,hp,hg⟩ := f.exists_splitSpan
  let π : (fpObj (R := R)) S ⟶ coord X := fpHom p
  let ι : (fpObj (R := R)) S ⟶ coord Y := fpHom S.subtype
  let s : QSpan X Y :=
    ⟨(fpObj (R := R)) S,π,ι,deflation_of_surj S p hp,inclusionInflation S ((pidSubmodule_saturated_iff_split S).2 hsp)⟩
  refine ⟨Quillen.Q.mkHom (E R).deflation (E R).inflation s, ?_⟩
  change spanRoof s = f
  suffices he : (spanRoof s).graph = f.graph by cases f; cases he; rfl
  ext ⟨y,x⟩
  rw [mem_spanRoof,hg]
  rfl

/-- The abstract quotient of admissible spans and the concrete graph roofs
have the same Hom sets for the actual finite projective exact category. -/
def originalHomEquiv (X Y : QuillenFreeOver R) : (qobj X ⟶ qobj Y) ≃ (X ⟶ Y) :=
  Equiv.ofBijective qHomToRoof ⟨qHomToRoof.injective,qHomToRoof_surjective X Y⟩

#print axioms deflation_of_surj
#print axioms qHomToRoof_surjective
#print axioms originalHomEquiv


private abbrev R₁ : (FP R) := ⟨ModuleCat.of R R, inferInstance, inferInstance⟩
private abbrev testVector (B : (FP R)) (b : B.obj) : (R₁ (R := R)) ⟶ B :=
  (property R).homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R B.obj b))

private theorem pullback_points {B C D : (FP R)} {r : B ⟶ D} {l : C ⟶ D} [HasPullback r l]
    (b : B.obj) (c : C.obj) (he : r.hom b = l.hom c) :
    ∃ z : (pullback r l).obj, (pullback.fst r l).hom z = b ∧ (pullback.snd r l).hom z = c := by
  have hw : testVector B b ≫ r = testVector C c ≫ l := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change r.hom.hom (LinearMap.toSpanSingleton R B.obj b 1) =
      l.hom.hom (LinearMap.toSpanSingleton R C.obj c 1)
    simpa only [LinearMap.toSpanSingleton_apply_one] using he
  let v := pullback.lift (testVector B b) (testVector C c) hw
  refine ⟨v.hom (1 : R), ?_, ?_⟩
  · have h : v ≫ pullback.fst r l = testVector B b := pullback.lift_fst ..
    exact (DFunLike.congr_fun (congrArg (fun f => f.hom.hom) h) 1).trans
      (LinearMap.toSpanSingleton_apply_one R _ _)
  · have h : v ≫ pullback.snd r l = testVector C c := pullback.lift_snd ..
    exact (DFunLike.congr_fun (congrArg (fun f => f.hom.hom) h) 1).trans
      (LinearMap.toSpanSingleton_apply_one R _ _)

private theorem roof_ext {X Y : QuillenFreeOver R} {u v : X ⟶ Y} (he : u.graph=v.graph) : u=v := by
  cases u; cases v; cases he; rfl

theorem qHomToRoof_id (X : QuillenFreeOver R) : qHomToRoof (X := X) (𝟙 (qobj X)) = 𝟙 X := by
  apply roof_ext
  ext ⟨y,x⟩
  change (y,x) ∈ (spanRoof (Span.id (coord X))).graph ↔ y-x=0
  rw [mem_spanRoof,sub_eq_zero]
  change (∃ a : ModuleAt X, a=y ∧ a=x) ↔ y=x
  exact ⟨fun ⟨_,h₁,h₂⟩ => h₁.symm.trans h₂, fun h => ⟨y,rfl,h⟩⟩

theorem qHomToRoof_comp {X Y Z : QuillenFreeOver R} (f : qobj X ⟶ qobj Y) (g : qobj Y ⟶ qobj Z) :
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
    let : HasPullback t.l s.r := (E R).deflation.hasPullback s.r t.wl
    let pb : HasPullback s.r t.l := hasPullback_symmetry t.l s.r
    obtain ⟨v,hv,hv'⟩ := @pullback_points R _ _ _ s.apex t.apex (coord Y) s.r t.l pb a b (ha.trans hb.symm)
    exact ⟨v,congrArg t.r.hom hv',congrArg s.l.hom hv⟩

/-- The coordinate-skeleton embedding into the external, original Q-category. -/
def graphToOriginalQ : QuillenFreeOver R ⥤ (E R).QCategory where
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

def graphToOriginalQ_fullyFaithful : (graphToOriginalQ (R := R)).FullyFaithful where
  preimage {X Y} f := originalHomEquiv X Y f
  map_preimage {X Y} f := (originalHomEquiv X Y).symm_apply_apply f
  preimage_map {X Y} f := (originalHomEquiv X Y).apply_symm_apply f

#print axioms qHomToRoof_comp
#print axioms graphToOriginalQ_fullyFaithful


instance : (graphToOriginalQ (R := R)).Faithful := (graphToOriginalQ_fullyFaithful (R := R)).faithful
instance : (graphToOriginalQ (R := R)).Full := (graphToOriginalQ_fullyFaithful (R := R)).full

instance : (graphToOriginalQ (R := R)).EssSurj where
  mem_essImage Y := by
    obtain ⟨⟨B⟩⟩ := Y
    let : Module.Finite R B.obj := B.property.1
    let : Module.Projective R B.obj := B.property.2
    obtain ⟨X,⟨e⟩⟩ := QuillenFreeOver.exists_coordinateObject (R := R) B.obj
    let i : coord X ≅ B := (property R).isoMk e.toModuleIso
    exact ⟨X,⟨(E R).qIsoOfIso i⟩⟩

instance : (graphToOriginalQ (R := R)).IsEquivalence where

/-- An equivalence with the actual standard Q-construction on finite projective
integer modules. Full faithfulness is computed by the genuine graphs of spans. -/
def graphOriginalQEquivalence : QuillenFreeOver R ≌ (E R).QCategory :=
  (graphToOriginalQ (R := R)).asEquivalence

#print axioms graphOriginalQEquivalence
end
end K124.PIDExternal
