import Quillen.Resolution.LengthOne
import Quillen.GTheory.FiniteModules.LocalizationSequence
import Mathlib.LinearAlgebra.FreeModule.PID

open CategoryTheory CategoryTheory.ExactCategory CategoryTheory.Limits
open scoped ZeroObject
namespace K124NativeResolution
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]

abbrev Sm := SmallModel.{u} (FGModuleCat.{u} R)
abbrev raw : Sm R ⥤ ModuleCat.{u} R :=
  (equivSmallModel (FGModuleCat.{u} R)).inverse ⋙ forget₂ _ (ModuleCat.{u} R)
abbrev ambient := abelianExactStructure (Sm R)
def TF : ObjectProperty (Sm R) := fun X => Module.IsTorsionFree R ((raw R).obj X)

instance : (TF R).IsClosedUnderIsomorphisms where
  of_iso e hx := by
    let d := ((raw R).mapIso e).toLinearEquiv
    let : Module.IsTorsionFree R _ := hx
    exact d.symm.injective.moduleIsTorsionFree d.symm d.symm.map_smul

instance : (TF R).ContainsZero where
  exists_zero := by
    refine ⟨0,isZero_zero _,?_⟩
    let : Subsingleton ((raw R).obj 0) := ModuleCat.subsingleton_of_isZero ((raw R).map_isZero (isZero_zero _))
    exact Module.IsTorsionFree.of_smul_eq_zero (fun _ _ _ => Or.inr (Subsingleton.elim _ _))

instance : (ambient R).IsExtensionClosed (TF R) where
  prop_middle {S} hs ha hc := by
    let T := S.map (raw R)
    have he : T.ShortExact := (show S.ShortExact from hs).map_of_exact (raw R)
    let : Module.IsTorsionFree R T.X₁ := ha
    let : Module.IsTorsionFree R T.X₃ := hc
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r y hy
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have hgy : T.g.hom y = 0 := by
        apply (smul_eq_zero.1 _).resolve_left hr
        rw [← T.g.hom.map_smul,hy,map_zero]
      obtain ⟨x,hx⟩ := (T.moduleCat_exact_iff.1 he.exact) y hgy
      change T.f.hom x = y at hx
      have hfx : T.f.hom (r • x) = T.f.hom 0 := by rw [map_smul,hx,hy,map_zero]
      have hzero : x = 0 := (smul_eq_zero.1 (he.moduleCat_injective_f hfx)).resolve_left hr
      rw [← hx,hzero,map_zero]

instance : (TF R).IsClosedUnderFiniteProducts := (ambient R).extensionClosed_finiteProducts (TF R)

instance : (ambient R).IsAdmissibleSubobjectClosed (TF R) where
  prop_subobject {X Y} f hf hy := by
    let : Module.IsTorsionFree R ((raw R).obj Y) := hy
    let : Mono f := (ambient R).mono_of_inflation hf
    let g := (raw R).map f
    exact ((ModuleCat.mono_iff_injective g).1 inferInstance).moduleIsTorsionFree g.hom g.hom.map_smul

/-- Every finite module has an actual deflation from a finite free module,
transported into the chosen small category. -/
theorem exists_free_cover (M : Sm R) : Nonempty (Quillen.Resolution.Cover (ambient R) (TF R) M) := by
  let e := equivSmallModel.{u} (FGModuleCat.{u} R)
  let N := e.inverse.obj M
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R N
  let U := FGModuleCat.of R (Fin n → R)
  let q : U ⟶ N := (ModuleCat.isFG R).homMk (ModuleCat.ofHom f)
  let i : e.functor.obj U ⟶ M := e.functor.map q ≫ (e.counitIso.app M).hom
  refine ⟨⟨e.functor.obj U, ?_, i, ?_⟩⟩
  · let : Module.IsTorsionFree R ((𝟭 (FGModuleCat.{u} R)).obj U) :=
      inferInstanceAs (Module.IsTorsionFree R (Fin n → R))
    let eqv := (FGModuleCat.isoToLinearEquiv (e.unitIso.app U)).symm
    change Module.IsTorsionFree R (e.inverse.obj (e.functor.obj U))
    exact eqv.injective.moduleIsTorsionFree eqv eqv.map_smul
  · have hq : Epi q := (forget₂ (FGModuleCat R) (ModuleCat R)).epi_of_epi_map
        ((ModuleCat.epi_iff_surjective _).2 hf)
    change (Conflations.deflation _ ShortComplex.ShortExact) i
    rw [shortExact_deflation_eq_epimorphisms]
    exact (inferInstance : Epi i)

/-- The exact subcategory of finite torsion-free modules computes the original
finite-module G-theory. Its map is induced by the inclusion. -/
def torsionFreeKToG (n : ℕ) : (ExactSubcategory.exactStructure (ambient R) (TF R)).K n ≃*
    Quillen.FiniteModuleLocalization.G R n :=
  (MulEquiv.ofBijective (Quillen.Resolution.inclusionKMap (ambient R) (TF R) n)
    (Quillen.Resolution.inclusionKMap_bijective_of_covers (ambient R) (TF R) (exists_free_cover R) n)).trans
    (Quillen.FiniteModuleLocalization.smallAbelianKEquiv R n).symm

omit [IsNoetherianRing R] in
/-- For a PID each and every module in this computing category is free. -/
theorem every_object_free [IsPrincipalIdealRing R] (M : (TF R).FullSubcategory) :
    Module.Free R ((raw R).obj M.obj) := by
  let : Module.IsTorsionFree R ((raw R).obj M.obj) := M.property
  let : Module.Finite R ((raw R).obj M.obj) := ( (equivSmallModel (FGModuleCat.{u} R)).inverse.obj M.obj).property
  infer_instance

#print axioms exists_free_cover
#print axioms torsionFreeKToG
#print axioms every_object_free

end
end K124NativeResolution
