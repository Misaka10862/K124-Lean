import QuillenRankStrata
import Quillen.KTheory.Basic
import Quillen.Aglib.Algebra.Category.ModuleCat.FiniteProjective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Comparison with the original restricted-span Q-construction from
kangxyz/quillen-k-theory. The target category is finite projective integer
modules with its inherited exact structure, not a category on assumed arrows. -/

namespace K124.ExternalQuillen
open CategoryTheory CategoryTheory.ExactCategory
open K124.QuillenFreeZ
open Quillen.FiniteProjectiveModule
noncomputable section

abbrev FP := Quillen.FiniteProjectiveModule.Category.{0,0} ℤ
abbrev E := Quillen.FiniteProjectiveModule.exactStructure.{0,0} ℤ
abbrev coord (X : QuillenFreeZ) : FP :=
  ⟨ModuleCat.of ℤ (ModuleAt X), inferInstance, inferInstance⟩
abbrev qobj (X : QuillenFreeZ) : E.QCategory := Quillen.Q.of E.deflation E.inflation (coord X)
abbrev QSpan (X Y : QuillenFreeZ) := Span E.deflation E.inflation (coord X) (coord Y)

private theorem defl_surj {B A : FP} (p : B ⟶ A) (hp : E.deflation p) :
    Function.Surjective p.hom.hom := by
  obtain ⟨U,i,h,hs⟩ := hp
  let S := ShortComplex.mk i p h
  let split := splittingOfConflation ℤ S hs
  intro x
  exact ⟨split.s.hom x, DFunLike.congr_fun (congrArg (fun f => f.hom.hom) split.s_g) x⟩

private def infl_retr {B A : FP} (i : B ⟶ A) (hi : E.inflation i) :
    { r : A.obj →ₗ[ℤ] B.obj // ∀ x, r (i.hom x) = x } := by
  let p := hi.choose_spec.choose
  let h := hi.choose_spec.choose_spec.choose
  let S := ShortComplex.mk i p h
  let split := splittingOfConflation ℤ S hi.choose_spec.choose_spec.choose_spec
  exact ⟨split.r.hom.hom, fun x => DFunLike.congr_fun (congrArg (fun f => f.hom.hom) split.f_r) x⟩

/-- Image of the standard pair of legs in Y × X, on actual admissible spans. -/
def spanRoof {X Y : QuillenFreeZ} (s : QSpan X Y) : X ⟶ Y where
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

theorem mem_spanRoof {X Y : QuillenFreeZ} (s : QSpan X Y) (y : ModuleAt Y) (x : ModuleAt X) :
    (y,x) ∈ (spanRoof s).graph ↔ ∃ a : s.apex.obj, s.r.hom a = y ∧ s.l.hom a = x := by
  change (∃ a : s.apex.obj, (s.r.hom a,s.l.hom a) = (y,x)) ↔ _
  simp only [Prod.mk.injEq]

private def isoImage {X Y : QuillenFreeZ} (s : QSpan X Y) :
    s.apex.obj ≃ₗ[ℤ] (spanRoof s).graph := by
  let pair := s.r.hom.hom.prod s.l.hom.hom
  refine LinearEquiv.ofBijective pair.rangeRestrict ⟨?_,fun ⟨y,a,ha⟩ => ⟨a,Subtype.ext ha⟩⟩
  intro a b h
  obtain ⟨r,hr⟩ := infl_retr s.r s.wr
  apply (Function.LeftInverse.injective hr)
  exact congrArg (fun x : pair.range => x.val.1) h

private theorem isoImage_val {X Y : QuillenFreeZ} (s : QSpan X Y) (x : s.apex.obj) :
    (isoImage s x).val = (s.r.hom x,s.l.hom x) := rfl

private theorem ext_roof {X Y : QuillenFreeZ} {f g : X ⟶ Y} (h : f.graph=g.graph) : f=g := by
  cases f; cases g; cases h; rfl

theorem sameRoof_iff_sameQHom {X Y : QuillenFreeZ} (s t : QSpan X Y) :
    spanRoof s = spanRoof t ↔ Quillen.Q.mkHom E.deflation E.inflation s =
      Quillen.Q.mkHom E.deflation E.inflation t := by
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
    let e : s.apex ≅ t.apex := (property ℤ).isoMk u.toModuleIso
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
def qHomToRoof {X Y : QuillenFreeZ} : (qobj X ⟶ qobj Y) ↪ (X ⟶ Y) where
  toFun := Quotient.lift spanRoof (fun s t h => (sameRoof_iff_sameQHom s t).2 (Quotient.sound h))
  inj' := by
    rintro ⟨s⟩ ⟨t⟩ h
    exact (sameRoof_iff_sameQHom s t).1 h

#print axioms sameRoof_iff_sameQHom
#print axioms qHomToRoof

end
end K124.ExternalQuillen
