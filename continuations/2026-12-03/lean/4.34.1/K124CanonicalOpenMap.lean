import K124CanonicalProjectiveComparison
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.BaseChange

open CategoryTheory CategoryTheory.ExactCategory CategoryTheory.Limits
open Quillen.FiniteModuleLocalization
namespace K124NativeResolution
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (S : Submonoid R)

private theorem localizationProjective (M : Quillen.FiniteProjectiveModule.Category.{u,u} R) :
    Module.Projective (Localization S) (M.obj.localizedModule S) := by
  let : Module.Finite R M.obj := M.property.1
  obtain ⟨s,hs⟩ := Module.projective_def.mp M.property.2
  let : Module.IsTorsionFree R M.obj := hs.injective.moduleIsTorsionFree s s.map_smul
  obtain ⟨n,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := M.obj)
  let e := (IsLocalizedModule.isBaseChange S (Localization S) (M.obj.localizedModuleMkLinearMap S)).equiv
  exact Module.Projective.of_basis ((b.baseChange (Localization S)).map e)

/-- Localize each finite projective module and each genuine linear map. -/
def projectiveOpenFunctor : Quillen.FiniteProjectiveModule.Category.{u,u} R ⥤
    Quillen.FiniteProjectiveModule.Category.{u,u} (Localization S) :=
  (Quillen.FiniteProjectiveModule.property (Localization S)).lift
    ((Quillen.FiniteProjectiveModule.property R).ι ⋙ ModuleCat.localizedModuleFunctor S)
    (fun M => ⟨((ModuleCat.FiniteLocalization.functor S).obj ((forgetProjective R).obj M)).property,
       localizationProjective S M⟩)

instance : (projectiveOpenFunctor S).Additive where
  map_add {X Y} f g := by
    apply ObjectProperty.hom_ext
    exact ((Quillen.FiniteProjectiveModule.property R).ι ⋙ ModuleCat.localizedModuleFunctor S).map_add

/-- Genuine scalar localization preserves the split exact structures. -/
def projectiveOpenExact : ExactFunctor (PE R) (Quillen.FiniteProjectiveModule.exactStructure (Localization S)) where
  toFunctor := projectiveOpenFunctor S
  map_conflation K hK := (Quillen.FiniteProjectiveModule.conflation_iff_nonempty_splitting _ _).2
    ⟨(Quillen.FiniteProjectiveModule.splittingOfConflation R K hK).map (projectiveOpenFunctor S)⟩

variable [IsDomain (Localization S)] [IsPrincipalIdealRing (Localization S)]

private def openComparisonSquare :
    ((canonicalProjectiveToG R).comp (exactFunctor S).smallModel).toFunctor ≅
      ((projectiveOpenExact S).comp (canonicalProjectiveToG (Localization S))).toFunctor := by
  let e := equivSmallModel.{u} (FGModuleCat.{u} R)
  let L := (ModuleCat.FiniteLocalization.functor S) ⋙
    (equivSmallModel.{u} (FGModuleCat.{u} (Localization S))).functor
  refine NatIso.ofComponents (fun X => L.mapIso (e.unitIso.app ((forgetProjective R).obj X)).symm) ?_
  intro X Y f
  change L.map (e.inverse.map (e.functor.map ((forgetProjective R).map f))) ≫ L.map (e.unitIso.inv.app _) =
    L.map (e.unitIso.inv.app _) ≫ L.map ((forgetProjective R).map f)
  rw [← L.map_comp, ← L.map_comp]
  exact congrArg L.map (e.unitIso.inv.naturality ((forgetProjective R).map f))

/-- The K/G resolution comparisons commute with the two *prescribed* scalar-localization maps. -/
theorem projectiveKToG_open_naturality (n : ℕ) :
    (localizationKMap S n).comp (projectiveKToG R n).toMonoidHom =
    (projectiveKToG (Localization S) n).toMonoidHom.comp ((projectiveOpenExact S).universalKMap n) := by
  have h := ExactFunctor.universalKMap_eq_of_natIso (openComparisonSquare S) n
  rw [ExactFunctor.universalKMap_comp,ExactFunctor.universalKMap_comp,
    ExactFunctor.universalKMap_eq_KMap (exactFunctor S).smallModel] at h
  simpa only [projectiveKToG_isCanonical, localizationKMap, ExactFunctor.smallKMap] using h

omit [IsDomain (Localization S)] [IsPrincipalIdealRing (Localization S)] in
private theorem awayPID (p : ℕ) : IsPrincipalIdealRing (Away p) where
  principal I := by
    have h := Submodule.IsPrincipal.map_ringHom (algebraMap ℤ (Away p))
      (IsPrincipalIdealRing.principal (I.under ℤ))
    rwa [IsLocalization.map_under (Submonoid.powers (p : ℤ))] at h

/-- On the prime-inverted integers the transported arrow is precisely the
map of the original projective exact categories induced by scalar localization. -/
theorem integer_openMap_isCanonical (p : ℕ) [Fact p.Prime] (n : ℕ) :
    openMap p n = (projectiveOpenExact (Submonoid.powers (p : ℤ))).universalKMap n := by
  let : IsPrincipalIdealRing (Away p) := awayPID p
  let : IsDomain (Away p) := IsLocalization.isDomain_localization <| by
    rintro _ ⟨m,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  let e := projectiveKToG (Away p) n
  apply MonoidHom.ext
  intro x
  apply e.injective
  change e (e.symm ((localizationKMap (Submonoid.powers (p : ℤ)) n) (projectiveKToG ℤ n x))) = _
  rw [e.apply_symm_apply]
  exact DFunLike.congr_fun (projectiveKToG_open_naturality (Submonoid.powers (p : ℤ)) n) x

theorem canonicalProjectiveIntegerK124LocalizationExact (p : ℕ) [Fact p.Prime] :
    (residueTransfer p 124).range =
      ((projectiveOpenExact (Submonoid.powers (p : ℤ))).universalKMap 124).ker ∧
    ((projectiveOpenExact (Submonoid.powers (p : ℤ))).universalKMap 124).range =
      (closedBoundary p 123).ker := by
  rw [← integer_openMap_isCanonical]
  exact projectiveIntegerK124LocalizationExact p

#print axioms integer_openMap_isCanonical
#print axioms canonicalProjectiveIntegerK124LocalizationExact

#print axioms projectiveOpenExact
#print axioms projectiveKToG_open_naturality
end
end K124NativeResolution
