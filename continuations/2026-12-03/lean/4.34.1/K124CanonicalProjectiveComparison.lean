import K124ProjectiveLocalization

open CategoryTheory CategoryTheory.ExactCategory CategoryTheory.Limits
open Quillen.FiniteModuleLocalization
namespace K124NativeResolution
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Forget projectivity, retaining the very same finite module and map. -/
def forgetProjective : Quillen.FiniteProjectiveModule.Category.{u,u} R ⥤ FGModuleCat.{u} R :=
  (ModuleCat.isFG R).lift (Quillen.FiniteProjectiveModule.property R).ι (fun X => X.property.1)

instance : (forgetProjective R).Additive where
  map_add := rfl

def forgetProjectiveExact : ExactFunctor (PE R) (ModuleCat.finiteModuleExactStructure.{u,u} R) where
  toFunctor := forgetProjective R
  map_conflation S h := by
    let F := forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)
    let T := S.map (forgetProjective R)
    have hm : (T.map F).ShortExact := h
    change T.ShortExact
    exact ShortComplex.ShortExact.mk' ((T.exact_map_iff_of_faithful F).1 hm.exact)
      (F.mono_of_mono_map hm.mono_f) (F.epi_of_epi_map hm.epi_g)

def canonicalProjectiveToG :
    ExactFunctor (PE R) (ModuleCat.finiteModuleExactStructure.{u,u} R).smallModel.{u} :=
  (forgetProjectiveExact R).comp (ModuleCat.finiteModuleExactStructure.{u,u} R).originalToSmallModel

private def inclusionSquare :
    (((projectiveComparison R).comp (canonicalProjectiveToG R)).comp (smallModelToAbelian R)).toFunctor ≅
    (Quillen.Resolution.exactInclusion (ambient R) (TF R)).toFunctor :=
  NatIso.ofComponents (fun X => (equivSmallModel.{u} (FGModuleCat.{u} R)).counitIso.app X.obj) (by
    intro X Y f
    exact (equivSmallModel.{u} (FGModuleCat.{u} R)).counitIso.hom.naturality f.hom)

/-- The resolution isomorphism's forward map is the real inclusion of
finite projectives into finite modules, with the library's own small-model choice. -/
theorem projectiveKToG_isCanonical (n : ℕ) :
    (projectiveKToG R n).toMonoidHom = (canonicalProjectiveToG R).universalKMap n := by
  let Q := (projectiveComparison R).universalKEquivOfMapQIsEquivalence n
  let S := smallAbelianKEquiv R n
  have sq := ExactFunctor.universalKMap_eq_of_natIso (inclusionSquare R) n
  rw [ExactFunctor.universalKMap_comp,ExactFunctor.universalKMap_comp,
    ExactFunctor.universalKMap_eq_KMap (smallModelToAbelian R),
    ExactFunctor.universalKMap_eq_KMap (Quillen.Resolution.exactInclusion (ambient R) (TF R))] at sq
  apply MonoidHom.ext
  intro a
  obtain ⟨b,rfl⟩ := Q.surjective a
  apply S.injective
  change S (S.symm ((Quillen.Resolution.inclusionKMap (ambient R) (TF R) n) (Q.symm (Q b)))) = _
  rw [Q.symm_apply_apply,S.apply_symm_apply]
  exact (DFunLike.congr_fun sq b).symm

#print axioms projectiveKToG_isCanonical
end
end K124NativeResolution
