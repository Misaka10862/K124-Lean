import K124TorsionFreeResolution
import Quillen.Aglib.Algebra.Category.ModuleCat.FiniteProjective
import Quillen.KTheory.Map.UniverseComparison

open CategoryTheory CategoryTheory.ExactCategory CategoryTheory.Limits
namespace K124NativeResolution
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
abbrev Src := (TF R).FullSubcategory
abbrev TFE := ExactSubcategory.exactStructure (ambient R) (TF R)
abbrev PE := Quillen.FiniteProjectiveModule.exactStructure.{u,u} R

def toProjective : Src R ⥤ Quillen.FiniteProjectiveModule.Category.{u,u} R :=
  (Quillen.FiniteProjectiveModule.property R).lift ((TF R).ι ⋙ raw R) (fun M => by
    change Module.Finite R ((raw R).obj M.obj) ∧ Module.Projective R ((raw R).obj M.obj)
    have := every_object_free R M
    exact ⟨((equivSmallModel (FGModuleCat.{u} R)).inverse.obj M.obj).property, Module.Projective.of_free⟩)

instance : (toProjective R).Full := by unfold toProjective; infer_instance
instance : (toProjective R).Faithful := by unfold toProjective; infer_instance
instance : (toProjective R).Additive where
  map_add {X Y} f g := by
    apply ObjectProperty.hom_ext
    exact ((TF R).ι ⋙ raw R).map_add (f := f) (g := g)

instance : (toProjective R).EssSurj where
  mem_essImage B := by
    let e := equivSmallModel.{u} (FGModuleCat.{u} R)
    let N : FGModuleCat R := ⟨B.obj,B.property.1⟩
    let M := e.functor.obj N
    let d := (FGModuleCat.isoToLinearEquiv (e.unitIso.app N)).symm
    have hN : Module.IsTorsionFree R B.obj := by
      obtain ⟨s,hs⟩ := Module.projective_def.mp B.property.2
      exact hs.injective.moduleIsTorsionFree s s.map_smul
    have hM : TF R M := by
      let : Module.IsTorsionFree R ((𝟭 (FGModuleCat R)).obj N) := hN
      exact d.injective.moduleIsTorsionFree d d.map_smul
    exact ⟨⟨M,hM⟩,⟨(Quillen.FiniteProjectiveModule.property R).isoMk d.toModuleIso⟩⟩

instance : (toProjective R).IsEquivalence where

local instance : (toProjective R).asEquivalence.functor.Additive :=
  inferInstanceAs (toProjective R).Additive

theorem toProjective_conflation_iff (S : ShortComplex (Src R)) :
    (PE R).conflation (S.map (toProjective R)) ↔ (TFE R).conflation S := by
  let T := S.map (TF R).ι
  change (T.map (raw R)).ShortExact ↔ T.ShortExact
  constructor
  · intro h
    exact ShortComplex.ShortExact.mk' ((T.exact_map_iff_of_faithful (raw R)).1 h.exact)
      ((raw R).mono_of_mono_map h.mono_f) ((raw R).epi_of_epi_map h.epi_g)
  · exact fun h => h.map_of_exact _

def projectiveComparison : ExactFunctor (TFE R) (PE R) where
  toFunctor := toProjective R
  map_conflation S := (toProjective_conflation_iff R S).2

private theorem induced_structure :
    (PE R).ofEquivalence (toProjective R).asEquivalence = TFE R := by
  apply ExactStructure.ext_conflation
  funext S
  exact propext (toProjective_conflation_iff R S)

instance : (projectiveComparison R).mapQ.IsEquivalence := by
  let F := projectiveComparison R
  let : F.toFunctor.IsEquivalence := inferInstanceAs (toProjective R).IsEquivalence
  apply F.mapQ_isEquivalence_of_equivalence
  · intro X Y i h
    rw [← induced_structure R]
    exact ((PE R).ofEquivalence_inflation_iff (toProjective R).asEquivalence i).2 h
  · intro X Y f h
    rw [← induced_structure R]
    exact ((PE R).ofEquivalence_deflation_iff (toProjective R).asEquivalence f).2 h

/-- For a PID, genuine Q-theory of finite projective modules is finite-module
G-theory in every degree. The two comparison maps come from the torsion-free
subcategory and resolution, with the source and target universes retained. -/
def projectiveKToG (n : ℕ) : (PE R).K n ≃* Quillen.FiniteModuleLocalization.G R n :=
  ((projectiveComparison R).universalKEquivOfMapQIsEquivalence n).symm.trans (torsionFreeKToG R n)

#print axioms projectiveKToG
end
end K124NativeResolution
