import FieldRestrictionExact

noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry EtaleCohomology
namespace K124
variable (K : Type u) [Field K]
private abbrev Sh := Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}
private abbrev idObj := op (Scheme.Etale.mk (𝟙 (Spec (.of K))))

/-- Evaluation of the canonical sheaf-cohomology cokernel is the actual
ext connecting map on sections. -/
theorem fieldEtaleH1CokernelIso_π (S : ShortComplex (Sh K)) (hS : S.ShortExact) [Injective S.X₂] :
    cokernel.π (S.g.hom.app (idObj K)) ≫ (fieldEtaleH1CokernelIso K S hS).hom =
      AddCommGrpCat.ofHom (fieldEtaleSectionBoundary K S hS) := by
  let f := S.g.hom.app (idObj K)
  let g := AddCommGrpCat.ofHom (fieldEtaleSectionBoundary K S hS)
  have hfg : f ≫ g = 0 := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (fieldEtaleSectionBoundary_eq_zero_iff K S hS (f x)).mpr ⟨x,rfl⟩
  let T := ShortComplex.mk f g hfg
  have hT : T.Exact := (ShortComplex.ab_exact_iff T).mpr
    (fun y hy => (fieldEtaleSectionBoundary_eq_zero_iff K S hS y).mp hy)
  have : Epi g := (AddCommGrpCat.epi_iff_surjective g).mpr (fieldEtaleSectionBoundary_surjective K S hS)
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel f) hT.gIsCokernel WalkingParallelPair.one

/-- Evaluation of the continuous-cohomology cokernel is the actual connecting
morphism after the established H⁰ comparison with global sections. -/
theorem fieldContinuousH1CokernelIso_π (S : ShortComplex (Sh K)) (hS : S.ShortExact) [Injective S.X₂] :
    cokernel.π (S.g.hom.app (idObj K)) ≫ (fieldContinuousH1CokernelIso K S hS).hom =
      ((finiteGaloisSectionContinuousModuleH0BaseNatIso K).app S.X₃).inv ≫
        (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).map
          ((finiteGaloisSectionContinuousModuleComplex_shortExact K S hS).δ 0 1 rfl) := by
  let T := S.map (finiteGaloisSectionContinuousModuleComplexFunctor K)
  let hT := finiteGaloisSectionContinuousModuleComplex_shortExact K S hS
  let U := forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}
  let δ := hT.δ 0 1 rfl
  let E := ShortComplex.mk (HomologicalComplex.homologyMap T.g 0) δ (hT.comp_δ 0 1 rfl)
  have hE : E.Exact := hT.homology_exact₃ 0 1 rfl
  have : Epi δ := hT.epi_δ 0 1 rfl (finiteGaloisSectionContinuousModuleComplex_injective_isZero K S.X₂ 0)
  have hEA : (E.map U).Exact := hE.map U
  have : Epi (E.map U).g := by change Epi (U.map δ); infer_instance
  let f := U.map (HomologicalComplex.homologyMap T.g 0)
  let e := (cokernelIsCokernel f).coconePointUniqueUpToIso hEA.gIsCokernel
  let h0 := finiteGaloisSectionContinuousModuleH0BaseNatIso K
  let g := S.g.hom.app (idObj K)
  have hn : f ≫ (h0.app S.X₃).hom = (h0.app S.X₂).hom ≫ g := h0.hom.naturality S.g
  let c := cokernel.mapIso (f := f) g (h0.app S.X₂) (h0.app S.X₃) hn
  have hπe : cokernel.π f ≫ e.hom = U.map δ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel f) hEA.gIsCokernel WalkingParallelPair.one
  change cokernel.π g ≫ c.inv ≫ e.hom = (h0.app S.X₃).inv ≫ U.map δ
  have hπc : cokernel.π g ≫ c.inv = (h0.app S.X₃).inv ≫ cokernel.π f := by
    apply cokernel.π_desc
  rw [← Category.assoc, hπc, Category.assoc, hπe]

end K124
