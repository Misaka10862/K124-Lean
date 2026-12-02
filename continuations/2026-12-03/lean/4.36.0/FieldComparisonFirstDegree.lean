import FieldComparisonDimensionShift
import FieldH1Boundary

noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry EtaleCohomology
namespace K124
private abbrev Sh (K : Type u) [Field K] := Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}

/-- The chosen H¹ comparison sends the actual H⁰-to-H¹ connecting map to the
continuous connecting map, with the exact H⁰ comparison selected upstream. -/
theorem fieldChosenH1Comparison_delta (K : Type u) [Field K] (F : Sh K)
    (x : Sheaf.H.{u} (fieldInjectivePresentation F).X₃ 0) :
    fieldEtaleContinuousModuleEquiv K 1 F (Sheaf.H.δ (fieldInjectivePresentation_exact F) 0 1 rfl x) =
      (finiteGaloisSectionContinuousModuleComplex_shortExact K _
        (fieldInjectivePresentation_exact F)).δ 0 1 rfl
          (fieldEtaleContinuousModuleEquiv K 0 (fieldInjectivePresentation F).X₃ x) := by
  let S := fieldInjectivePresentation F
  let hS := fieldInjectivePresentation_exact F
  let e := fieldEtaleH1CokernelIso K S hS
  let c := fieldContinuousH1CokernelIso K S hS
  let a := fieldEtaleH0SectionsEquiv K S.X₃ x
  let v := cokernel.π (S.g.hom.app (op (Scheme.Etale.mk (𝟙 (Spec (.of K)))))) a
  let δ := Sheaf.H.δ hS 0 1 rfl
  have h₁ : e.hom v = δ x := by
    exact (ConcreteCategory.congr_hom (fieldEtaleH1CokernelIso_π K S hS) a).trans
      (congrArg δ ((fieldEtaleH0SectionsEquiv K S.X₃).symm_apply_apply x))
  have h₂ := ConcreteCategory.congr_hom (fieldContinuousH1CokernelIso_π K S hS) a
  change c.hom (e.inv (δ x)) = _
  exact (congrArg (fun y => c.hom (e.inv y)) h₁.symm).trans
    ((congrArg c.hom (Iso.hom_inv_id_apply e v)).trans h₂)

/-- Degree-zero compatibility for all coefficient maps implies degree-one
compatibility of the original comparison constructed using cokernels. -/
theorem fieldComparisonNaturalAt_one {K L : Type u} [Field K] [Field L] [PerfectField L]
    (f : K →+* L) (h0 : FieldComparisonNaturalAt f 0) : FieldComparisonNaturalAt f 1 := by
  intro F G φ x
  let P := etaleAbelianPullback (Spec.map (CommRingCat.ofHom f))
  let S := fieldInjectivePresentation F
  let T := fieldInjectivePresentation G
  let hS := fieldInjectivePresentation_exact F
  let hT := fieldInjectivePresentation_exact G
  let ψ : S.map P ⟶ T := extendFieldInjectivePresentation (hS.map_of_exact P) φ
  obtain ⟨z,hz⟩ := fieldEtaleSectionBoundary_surjective K S hS x
  let y := (fieldEtaleH0SectionsEquiv K S.X₃).symm z
  have hd : Sheaf.H.δ hS 0 1 rfl y = x := hz
  rw [← hd]
  let δL := (finiteGaloisSectionContinuousModuleComplex_shortExact L T hT).δ 0 1 rfl
  let m := HomologicalComplex.homologyMap (fieldModuleRestriction f ψ.τ₁) 1
  have hleft := fieldDerivedRestriction_delta f hS hT ψ 0 y
  have hmid := h0 S.X₃ T.X₃ ψ.τ₃ y
  have hright := ConcreteCategory.congr_hom (fieldModuleRestriction_delta f hS hT ψ 0)
    (fieldEtaleContinuousModuleEquiv K 0 S.X₃ y)
  exact (congrArg (fieldEtaleContinuousModuleEquiv L 1 G) hleft).trans
    ((fieldChosenH1Comparison_delta L G _).trans
      ((congrArg δL hmid).trans (hright.symm.trans
        (congrArg m (fieldChosenH1Comparison_delta K F y)).symm)))

theorem fieldComparisonNaturalAt_of_zero {K L : Type u} [Field K] [Field L] [PerfectField L]
    (f : K →+* L) (h0 : FieldComparisonNaturalAt f 0) : ∀ n, FieldComparisonNaturalAt f n
  | 0 => h0
  | 1 => fieldComparisonNaturalAt_one f h0
  | n+2 => fieldComparisonNaturalAt_step f n (fieldComparisonNaturalAt_of_zero f h0 (n+1))

end K124
