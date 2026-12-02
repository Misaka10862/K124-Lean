import K124PIDGraphFunctor
import K124OriginalGroupComparison
import QuillenAwayGraphSpan
import Quillen.CategoryTheory.QConstruction.SpanIsoNaturality
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

open CategoryTheory CategoryTheory.ExactCategory CategoryTheory.Limits
open scoped TensorProduct nonZeroDivisors
namespace K124.GraphBaseChange
open K124NativeResolution
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (p : R) (hp : p ≠ 0)
abbrev den {R : Type} [CommRing R] (p : R) := Submonoid.powers p
abbrev A {R : Type} [CommRing R] (p : R) := Localization (den p)
variable [IsDomain (A p)] [IsPrincipalIdealRing (A p)]
abbrev oldFunctor : QuillenFreeOver R ⥤ QuillenFreeOver (A p) :=
  QuillenFreeOver.awayFunctor p hp
abbrev vectorMap (X : QuillenFreeOver R) :
    QuillenFreeOver.ModuleAt X →ₗ[R] QuillenFreeOver.ModuleAt ((oldFunctor p hp).obj X) :=
  LinearMap.pi fun i : Fin X.rank => (Algebra.linearMap R (A p)).comp (LinearMap.proj i)

private theorem vector_localized (X : QuillenFreeOver R) : IsLocalizedModule (den p) (vectorMap p hp X) :=
  IsLocalizedModule.pi (den p) (fun _ : Fin X.rank => Algebra.linearMap R (A p))

def coordEquiv (X : QuillenFreeOver R) :
    ((PIDExternal.coord X).obj.localizedModule (den p)) ≃ₗ[A p]
      QuillenFreeOver.ModuleAt ((oldFunctor p hp).obj X) := by
  let : IsLocalizedModule (den p) ((PIDExternal.coord X).obj.localizedModuleMkLinearMap (den p)) :=
    ModuleCat.localizedModule_isLocalizedModule (PIDExternal.coord X).obj (den p)
  let : IsLocalizedModule (den p) (vectorMap p hp X) := vector_localized p hp X
  exact (IsLocalizedModule.isBaseChange (den p) (A p)
    ((PIDExternal.coord X).obj.localizedModuleMkLinearMap (den p))).equiv.symm.trans
      (IsLocalizedModule.isBaseChange (den p) (A p) (vectorMap p hp X)).equiv

theorem coordEquiv_mk (X : QuillenFreeOver R) (v : QuillenFreeOver.ModuleAt X) :
    coordEquiv p hp X ((PIDExternal.coord X).obj.localizedModuleMkLinearMap (den p) v) =
      vectorMap p hp X v := by
  let : IsLocalizedModule (den p) ((PIDExternal.coord X).obj.localizedModuleMkLinearMap (den p)) :=
    ModuleCat.localizedModule_isLocalizedModule (PIDExternal.coord X).obj (den p)
  let : IsLocalizedModule (den p) (vectorMap p hp X) := vector_localized p hp X
  simp only [coordEquiv, LinearEquiv.trans_apply, IsBaseChange.equiv_symm_apply,
    IsBaseChange.equiv_tmul, one_smul]

abbrev moveCoord (X : QuillenFreeOver R) :
    (projectiveOpenFunctor (den p)).obj (PIDExternal.coord X) ≅
      PIDExternal.coord ((oldFunctor p hp).obj X) :=
  (Quillen.FiniteProjectiveModule.property (A p)).isoMk (coordEquiv p hp X).toModuleIso

/-- Map the actual span by scalar localization, followed by the coordinate identifications. -/
def extendedSpan {X Y : QuillenFreeOver R} (s : PIDExternal.QSpan X Y) :
    PIDExternal.QSpan ((oldFunctor p hp).obj X) ((oldFunctor p hp).obj Y) := by
  let F := projectiveOpenExact (den p)
  let t := F.toQCompatibleFunctor.mapSpan s
  exact ⟨t.apex,t.l ≫ (moveCoord p hp X).hom,t.r ≫ (moveCoord p hp Y).hom,
    (PE (A p)).deflation_comp _ _ t.wl ((PE (A p)).deflation_of_iso (moveCoord p hp X)),
    (PE (A p)).inflation_comp _ _ t.wr ((PE (A p)).inflation_of_iso (moveCoord p hp Y))⟩

private theorem range_span_integral {M V L : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup L] [Module R L] [Module (A p) L] [IsScalarTower R (A p) L]
    [AddCommGroup V] [Module (A p) V] (m : M →ₗ[R] L) [IsLocalizedModule (den p) m]
    (g : L →ₗ[A p] V) : g.range = Submodule.span (A p) (Set.range (fun a => g (m a))) := by
  let h := IsLocalizedModule.isBaseChange (den p) (A p) m
  have hr : Submodule.span (A p) (Set.range (fun a => g (m a))) ≤ g.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨m a,rfl⟩
  apply le_antisymm _ hr
  rintro _ ⟨z,rfl⟩
  obtain ⟨z,rfl⟩ := h.equiv.surjective z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | tmul r a =>
    rw [h.equiv_tmul, g.map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)

private theorem movedLegValue {U : PIDExternal.FP R} (X : QuillenFreeOver R)
    (f : U ⟶ PIDExternal.coord X) (a : U.obj) :
    coordEquiv p hp X (((projectiveOpenFunctor (den p)).map f).hom
      (U.obj.localizedModuleMkLinearMap (den p) a)) = vectorMap p hp X (f.hom a) := by
  let : IsLocalizedModule (den p) ((PIDExternal.coord X).obj.localizedModuleMkLinearMap (den p)) :=
    ModuleCat.localizedModule_isLocalizedModule (PIDExternal.coord X).obj (den p)
  let : IsLocalizedModule (den p) (U.obj.localizedModuleMkLinearMap (den p)) :=
    ModuleCat.localizedModule_isLocalizedModule U.obj (den p)
  apply Eq.trans _ (coordEquiv_mk p hp X (f.hom a))
  apply congrArg (coordEquiv p hp X)
  exact IsLocalizedModule.map_apply (den p) (U.obj.localizedModuleMkLinearMap (den p))
    ((PIDExternal.coord X).obj.localizedModuleMkLinearMap (den p)) f.hom.hom a

/-- Scalar localization of the actual upstream span gives precisely the handoff
graph obtained by clearing denominators. The comparison is at each actual arrow. -/
theorem extendedSpan_roof {X Y : QuillenFreeOver R} (s : PIDExternal.QSpan X Y) :
    PIDExternal.spanRoof (extendedSpan p hp s) =
      (oldFunctor p hp).map (PIDExternal.spanRoof s) := by
  let t := extendedSpan p hp s
  let L := s.apex.obj.localizedModule (den p)
  let m := s.apex.obj.localizedModuleMkLinearMap (den p)
  let pair := t.r.hom.hom.prod t.l.hom.hom
  have hpair (a : s.apex.obj) : pair (m a) = (vectorMap p hp Y (s.r.hom a),vectorMap p hp X (s.l.hom a)) :=
    Prod.ext (movedLegValue p hp Y s.r a) (movedLegValue p hp X s.l a)
  have he : (PIDExternal.spanRoof t).graph = ((oldFunctor p hp).map (PIDExternal.spanRoof s)).graph := by
    rw [show ((oldFunctor p hp).map (PIDExternal.spanRoof s)).graph = _ from
      QuillenFreeOver.awayFunctor_graph_eq_span p hp (PIDExternal.spanRoof s)]
    change pair.range = _
    let : IsLocalizedModule (den p) m := ModuleCat.localizedModule_isLocalizedModule s.apex.obj (den p)
    rw [range_span_integral p m pair]
    apply congrArg (Submodule.span (A p))
    ext w
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨(s.r.hom a,s.l.hom a),(PIDExternal.mem_spanRoof s _ _).2 ⟨a,rfl,rfl⟩,(hpair a).symm⟩
    · rintro ⟨⟨y,x⟩,h,rfl⟩
      obtain ⟨a,rfl,rfl⟩ := (PIDExternal.mem_spanRoof s _ _).1 h
      exact ⟨a,hpair a⟩
  change PIDExternal.spanRoof t = _
  generalize (oldFunctor p hp).map (PIDExternal.spanRoof s) = v at he ⊢
  generalize PIDExternal.spanRoof t = u at he ⊢
  cases u; cases v; cases he; rfl

/-- Changing from the arbitrary localized module to standard coordinates intertwines
the two functors on all Q-morphisms; the comparison uses the exact apex pullbacks. -/
def graphScalarNaturality :
    PIDExternal.graphToOriginalQ (R := R) ⋙ (projectiveOpenExact (den p)).mapQ ≅
      oldFunctor p hp ⋙ PIDExternal.graphToOriginalQ (R := A p) :=
  NatIso.ofComponents (fun X => (PE (A p)).qIsoOfIso (moveCoord p hp X)) (by
    intro X Y f
    let E := PIDExternal.E R
    let L := projectiveOpenExact (den p)
    let u := (PIDExternal.graphToOriginalQ (R := R)).map f
    obtain ⟨s, hs⟩ := Quillen.IsoQuotient.mkHom_surjective (PIDExternal.qobj X).obj (PIDExternal.qobj Y).obj u
    have hu : Quillen.Q.mkHom E.deflation E.inflation s = u := hs
    have hsr : PIDExternal.spanRoof s = f := by
      exact (congrArg (PIDExternal.qHomToRoof (X := X) (Y := Y)) hu).trans
        ((PIDExternal.originalHomEquiv X Y).apply_symm_apply f)
    let t := extendedSpan p hp s
    have ht : Quillen.Q.mkHom (PE (A p)).deflation (PE (A p)).inflation t =
        (PIDExternal.graphToOriginalQ (R := A p)).map ((oldFunctor p hp).map f) := by
      apply (PIDExternal.originalHomEquiv ((oldFunctor p hp).obj X) ((oldFunctor p hp).obj Y)).injective
      exact ((extendedSpan_roof p hp s).trans (congrArg (oldFunctor p hp).map hsr)).trans
        ((PIDExternal.originalHomEquiv _ _).apply_symm_apply _).symm
    change L.mapQ.map u ≫ _ = _ ≫ (PIDExternal.graphToOriginalQ (R := A p)).map _
    rw [← hu, ← ht]
    let t₀ := L.toQCompatibleFunctor.mapSpan s
    exact (PE (A p)).qSpan_iso_naturality t₀ t (moveCoord p hp X) (moveCoord p hp Y)
      (Iso.refl _) (Category.id_comp _).symm (Category.id_comp _).symm)

#print axioms graphScalarNaturality
#print axioms extendedSpan_roof

end
end K124.GraphBaseChange
