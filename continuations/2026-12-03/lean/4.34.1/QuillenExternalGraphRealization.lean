import QuillenExternalGraph
open CategoryTheory CategoryTheory.ExactCategory
namespace K124.ExternalQuillen
open K124.QuillenFreeZ
open Quillen.FiniteProjectiveModule
noncomputable section

private abbrev fpObj (V : Type) [AddCommGroup V] [Module ℤ V] [Module.Finite ℤ V]
    [Module.Projective ℤ V] : FP := ⟨ModuleCat.of ℤ V, inferInstance, inferInstance⟩
private abbrev fpHom {A B : FP} (l : A.obj →ₗ[ℤ] B.obj) : A ⟶ B :=
  (property ℤ).homMk (ModuleCat.ofHom l)

/-- The quotient map from the admissible integral sublattice of a graph roof
is an actual deflation in the finite projective exact structure. -/
theorem deflation_of_surj {X Y : QuillenFreeZ} (S : Submodule ℤ (ModuleAt Y))
    (p : S →ₗ[ℤ] ModuleAt X) (hp : Function.Surjective p) :
    E.deflation (fpHom (A := fpObj S) (B := coord X) p) := by
  let K := LinearMap.ker p
  let C := fpObj K
  let i : C ⟶ fpObj S := fpHom K.subtype
  let π : fpObj S ⟶ coord X := fpHom p
  have hz : i ≫ π = 0 := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact x.property
  let T := ShortComplex.mk i π hz
  refine ⟨C,i,hz,?_⟩
  change (T.map (property ℤ).ι).ShortExact
  apply ShortComplex.ShortExact.mk'
  · apply ((T.map (property ℤ).ι).moduleCat_exact_iff_range_eq_ker).2
    exact Submodule.range_subtype K
  · exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).2 hp

private theorem inclusionInflation {Y : QuillenFreeZ} (S : Submodule ℤ (ModuleAt Y))
    (hs : ∀ n : ℤ, n ≠ 0 → ∀ y, n • y ∈ S → y ∈ S) :
    E.inflation (fpHom (A := fpObj S) (B := coord Y) S.subtype) := by
  let Q := ModuleAt Y ⧸ S
  let : Module.IsTorsionFree ℤ Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro n x hx
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      obtain ⟨y,rfl⟩ := S.mkQ_surjective x
      change n • (Submodule.Quotient.mk y : ModuleAt Y ⧸ S) = 0 at hx
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
      exact (Submodule.Quotient.mk_eq_zero S).2 (hs n hn y hx)
  let C := fpObj Q
  let i : fpObj S ⟶ coord Y := fpHom S.subtype
  let q : coord Y ⟶ C := fpHom S.mkQ
  have hz : i ≫ q = 0 := by
    apply ObjectProperty.hom_ext
    ext x
    exact (Submodule.Quotient.mk_eq_zero S).2 x.property
  let T := ShortComplex.mk i q hz
  refine ⟨C,q,hz,?_⟩
  change (T.map (property ℤ).ι).ShortExact
  apply ShortComplex.ShortExact.mk'
  · apply ((T.map (property ℤ).ι).moduleCat_exact_iff_range_eq_ker).2
    change S.subtype.range = S.mkQ.ker
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  · exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).2 S.mkQ_surjective

theorem qHomToRoof_surjective (X Y : QuillenFreeZ) :
    Function.Surjective (qHomToRoof (X := X) (Y := Y)) := by
  intro f
  obtain ⟨S,p,hsp,hp,hg⟩ := f.exists_splitSpan
  let π : fpObj S ⟶ coord X := fpHom p
  let ι : fpObj S ⟶ coord Y := fpHom S.subtype
  let s : QSpan X Y :=
    ⟨fpObj S,π,ι,deflation_of_surj S p hp,inclusionInflation S ((integerSubmodule_saturated_iff_split S).2 hsp)⟩
  refine ⟨Quillen.Q.mkHom E.deflation E.inflation s, ?_⟩
  change spanRoof s = f
  suffices he : (spanRoof s).graph = f.graph by cases f; cases he; rfl
  ext ⟨y,x⟩
  rw [mem_spanRoof,hg]
  rfl

/-- The abstract quotient of admissible spans and the concrete graph roofs
have the same Hom sets for the actual finite projective exact category. -/
def originalHomEquiv (X Y : QuillenFreeZ) : (qobj X ⟶ qobj Y) ≃ (X ⟶ Y) :=
  Equiv.ofBijective qHomToRoof ⟨qHomToRoof.injective,qHomToRoof_surjective X Y⟩

#print axioms deflation_of_surj
#print axioms qHomToRoof_surjective
#print axioms originalHomEquiv
end
end K124.ExternalQuillen
