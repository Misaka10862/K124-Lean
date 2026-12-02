import FieldRestrictionExact

noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry EtaleCohomology
namespace K124

private abbrev CatSheaf (K : Type u) [Field K] :=
  Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}
private abbrev specMap {K L : Type u} [Field K] [Field L] (f : K →+* L) :=
  Spec.map (CommRingCat.ofHom f)

def fieldInjectivePresentation {K : Type u} [Field K] (F : CatSheaf K) : ShortComplex (CatSheaf K) :=
  ShortComplex.mk (Injective.ι F) (cokernel.π _) (cokernel.condition _)

theorem fieldInjectivePresentation_exact {K : Type u} [Field K] (F : CatSheaf K) :
    (fieldInjectivePresentation F).ShortExact := by
  change (ShortComplex.mk (Injective.ι F) (cokernel.π _) (cokernel.condition _)).ShortExact
  exact { exact := ShortComplex.exact_cokernel _ }

instance {K : Type u} [Field K] (F : CatSheaf K) : Injective (fieldInjectivePresentation F).X₂ :=
  inferInstanceAs (Injective (Injective.under F))

def extendFieldInjectivePresentation {C : Type*} [Category* C] [Abelian C]
    {S T : ShortComplex C} (hS : S.ShortExact) [Injective T.X₂] (a : S.X₁ ⟶ T.X₁) : S ⟶ T := by
  haveI := hS.mono_f
  haveI := hS.epi_g
  let b := Injective.factorThru (a ≫ T.f) S.f
  have hb : S.f ≫ b = a ≫ T.f := Injective.comp_factorThru _ _
  have hz : S.f ≫ b ≫ T.g = 0 := by rw [← Category.assoc, hb, Category.assoc, T.zero, comp_zero]
  exact ⟨a,b,hS.exact.desc (b ≫ T.g) hz,hb.symm,(hS.exact.g_desc (b ≫ T.g) hz).symm⟩

/-- The original chosen NYLL comparison respects the connecting morphism of
its own injective presentation in every dimension-shifting step. -/
private theorem chosenComparison_delta (K : Type u) [Field K] (F : CatSheaf K) (n : ℕ)
    (x : Sheaf.H.{u} (fieldInjectivePresentation F).X₃ (n+1)) :
    fieldEtaleContinuousModuleEquiv K (n+2) F
      (Sheaf.H.δ (fieldInjectivePresentation_exact F) (n+1) (n+2) rfl x) =
        (finiteGaloisSectionContinuousModuleComplex_shortExact K _ (fieldInjectivePresentation_exact F)).δ
          (n+1) (n+2) rfl (fieldEtaleContinuousModuleEquiv K (n+1) (fieldInjectivePresentation F).X₃ x) := by
  let S := fieldInjectivePresentation F
  let hS := fieldInjectivePresentation_exact F
  let e := fieldEtaleInjectiveDimensionShift K S hS n
  let d := (finiteGaloisSectionContinuousModuleComplex_shortExact K S hS).δ (n+1) (n+2) rfl
  exact congrArg (fun z => d (fieldEtaleContinuousModuleEquiv K (n+1) S.X₃ z)) (e.symm_apply_apply x)

variable {K L : Type u} [Field K] [Field L] [PerfectField L]

/-- Commutation of the original objectwise comparison with geometric field
pullback, relative to an arbitrary morphism from the pulled-back coefficients. -/
def FieldComparisonNaturalAt (f : K →+* L) (n : ℕ) : Prop :=
  ∀ (F : CatSheaf K) (G : CatSheaf L) (φ : (etaleAbelianPullback (specMap f)).obj F ⟶ G)
    (x : Sheaf.H.{u} F n),
    fieldEtaleContinuousModuleEquiv L n G (fieldDerivedRestriction f φ n x) =
      HomologicalComplex.homologyMap (fieldModuleRestriction f φ) n (fieldEtaleContinuousModuleEquiv K n F x)

/-- Naturality in any positive degree promotes to the next degree for the
actual dimension-shift comparison, even when field pullback fails to preserve
the chosen injectives. -/
theorem fieldComparisonNaturalAt_step (f : K →+* L) (n : ℕ)
    (hn : FieldComparisonNaturalAt f (n+1)) : FieldComparisonNaturalAt f (n+2) := by
  intro F G φ x
  let P := etaleAbelianPullback (specMap f)
  let S := fieldInjectivePresentation F
  let T := fieldInjectivePresentation G
  let hS := fieldInjectivePresentation_exact F
  let hT := fieldInjectivePresentation_exact G
  let ψ : S.map P ⟶ T := extendFieldInjectivePresentation (hS.map_of_exact P) φ
  have hφ : ψ.τ₁ = φ := rfl
  let e := fieldEtaleInjectiveDimensionShift K S hS n
  obtain ⟨y,hy⟩ := e.surjective x
  have hd : Sheaf.H.δ hS (n+1) (n+2) rfl y = x := hy
  subst x
  let δL := (finiteGaloisSectionContinuousModuleComplex_shortExact L T hT).δ (n+1) (n+2) rfl
  let m := HomologicalComplex.homologyMap (fieldModuleRestriction f ψ.τ₁) (n+2)
  have hleft := fieldDerivedRestriction_delta f hS hT ψ (n+1) y
  have hmid := hn S.X₃ T.X₃ ψ.τ₃ y
  have hright := ConcreteCategory.congr_hom (fieldModuleRestriction_delta f hS hT ψ (n+1))
    (fieldEtaleContinuousModuleEquiv K (n+1) S.X₃ y)
  exact (congrArg (fieldEtaleContinuousModuleEquiv L (n+2) G) hleft).trans
    ((chosenComparison_delta L G n _).trans
      ((congrArg δL hmid).trans (hright.symm.trans
        (congrArg m (chosenComparison_delta K F n y)).symm)))

end K124
