import Nyll.EtaleCohomology.Classical.FieldEtaleDimensionShift
import Nyll.ClassFieldTheory.Algebra.Brauer.Cohomology
import Nyll.ValuedFieldTheory.Valuation.Completion.SeparableClosureAutTopology

noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleCohomology ValuationTheory.Completion
namespace K124

variable (K : Type u) [Field K]

private abbrev Gm := etaleMultiplicativeGroupSheaf (Spec (.of K))
private abbrev Stage := FiniteGaloisIntermediateField K (AlgebraicClosure K)

private def stageEval (E : Stage K) :
    ((finiteGaloisSectionDiagram K (Gm K)).obj E) ≃+ Additive Eˣ :=
  etaleMultiplicativeGroupSpecSectionsEquiv _ (.of E) (ξ K E)

private def stageIntoSep (E : Stage K) : E →ₐ[K] SeparableClosure K :=
  IntermediateField.inclusion (le_separableClosure K (AlgebraicClosure K) E.toIntermediateField)

private def stageUnits (E : Stage K) :
    (finiteGaloisSectionDiagram K (Gm K)).obj E ⟶ AddCommGrpCat.of (Additive (SeparableClosure K)ˣ) :=
  AddCommGrpCat.ofHom (((Units.map (stageIntoSep K E).toMonoidHom).toAdditive).comp
    (stageEval K E).toAddMonoidHom)

private theorem stage_compatible {E L : Stage K} (f : E ⟶ L) :
    (finiteGaloisSectionDiagram K (Gm K)).map f ≫ stageUnits K L = stageUnits K E := by
  apply ConcreteCategory.hom_ext
  intro s
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  change ((stageEval K L ((finiteGaloisSectionDiagram K (Gm K)).map f s)).toMul.val : AlgebraicClosure K) =
    ((stageEval K E s).toMul.val : AlgebraicClosure K)
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (IntermediateField.inclusion f.le).toRingHom))
    (etaleMultiplicativeGroupSectionsEquiv _ (finiteGaloisEtaleObject K E) s).toMul.val
  exact congrArg ((↑) : L → AlgebraicClosure K) h

private def unitCocone : Cocone (finiteGaloisSectionDiagram K (Gm K)) where
  pt := AddCommGrpCat.of (Additive (SeparableClosure K)ˣ)
  ι := { app := stageUnits K, naturality := fun E L f => by
           simpa using stage_compatible K f }

/-- Evaluation of geometric unit sections in the separable closure. -/
def fieldUnitColimitMap :
    finiteGaloisSectionColimit K (Gm K) ⟶ AddCommGrpCat.of (Additive (SeparableClosure K)ˣ) :=
  colimit.desc _ (unitCocone K)

private theorem eval_stage (E : Stage K) (s : (finiteGaloisSectionDiagram K (Gm K)).obj E) :
    fieldUnitColimitMap K (finiteGaloisSectionColimitι K (Gm K) E s) = stageUnits K E s :=
  ConcreteCategory.congr_hom (colimit.ι_desc (unitCocone K) E) s

theorem fieldUnitColimitMap_injective : Function.Injective (fieldUnitColimitMap K) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨E,s,rfl⟩ := finiteGaloisSectionColimit_exists_stage K (Gm K) x
  have hxE := (eval_stage K E s).symm.trans hx
  have hstage : Function.Injective (stageUnits K E) :=
    (Units.map_injective (stageIntoSep K E).injective).comp (stageEval K E).injective
  have hs := hstage (hxE.trans ((stageUnits K E).hom.map_zero).symm)
  rw [hs]
  exact (finiteGaloisSectionColimitι K (Gm K) E).hom.map_zero

theorem fieldUnitColimitMap_surjective : Function.Surjective (fieldUnitColimitMap K) := by
  intro z
  let a : SeparableClosure K := z.toMul.val
  let F := FiniteGaloisIntermediateField.adjoin K ({a} : Set (SeparableClosure K))
  have ha : a ∈ F.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin K {a} (Set.mem_singleton _)
  let i := (separableClosure K (AlgebraicClosure K)).val
  let E : Stage K := { F.toIntermediateField.map i with
    finiteDimensional := (F.toIntermediateField.equivMap i).toLinearEquiv.finiteDimensional
    isGalois := IsGalois.of_algEquiv (F.toIntermediateField.equivMap i) }
  let b : E := ⟨a.val, ⟨a, ha, rfl⟩⟩
  have hb : b ≠ 0 := by
    intro h
    apply z.toMul.ne_zero
    exact Subtype.ext (congrArg ((↑) : E → AlgebraicClosure K) h)
  let v := Additive.ofMul (Units.mk0 b hb)
  refine ⟨finiteGaloisSectionColimitι K (Gm K) E ((stageEval K E).symm v), ?_⟩
  refine (eval_stage K E _).trans ?_
  change (Units.map (stageIntoSep K E).toMonoidHom).toAdditive
    ((stageEval K E) ((stageEval K E).symm v)) = z
  rw [AddEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  apply Units.ext
  rfl

/-- The geometric stalk of the actual étale unit sheaf is the separable closure's units. -/
def fieldUnitColimitEquiv : finiteGaloisSectionColimit K (etaleMultiplicativeGroupSheaf (Spec (.of K))) ≃+
    Additive (SeparableClosure K)ˣ :=
  AddEquiv.ofBijective (fieldUnitColimitMap K).hom
    ⟨fieldUnitColimitMap_injective K, fieldUnitColimitMap_surjective K⟩

theorem fieldUnitColimitEquiv_action (σ : Gal(AlgebraicClosure K/K))
    (x : finiteGaloisSectionColimit K (Gm K)) :
    fieldUnitColimitEquiv K ((finiteGaloisSectionColimitTopRep K (Gm K)).ρ σ x) =
      (ClassFieldTheory.Brauer.unitsRep K).ρ (separableClosureAutContinuousEquiv K σ)
        (fieldUnitColimitEquiv K x) := by
  obtain ⟨E,s,rfl⟩ := finiteGaloisSectionColimit_exists_stage K (Gm K) x
  let τ := AlgEquiv.restrictNormalHom E σ
  let t := (fieldGaloisSheafAction K E (Gm K) τ).asIso.hom s
  have ht : (finiteGaloisSectionColimitTopRep K (Gm K)).ρ σ
      (finiteGaloisSectionColimitι K (Gm K) E s) = finiteGaloisSectionColimitι K (Gm K) E t :=
    ConcreteCategory.congr_hom (finiteGaloisSectionColimitAction_ι K (Gm K) σ E) s
  rw [ht]
  have h := fieldGaloisSheafAction_units K E τ s
  change stageEval K E t = _ at h
  change fieldUnitColimitMap K _ = (ClassFieldTheory.Brauer.unitsRep K).ρ _
    (fieldUnitColimitMap K _)
  rw [eval_stage K E t, eval_stage K E s]
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  change ((stageEval K E t).toMul.val : AlgebraicClosure K) =
    ((separableClosureAutContinuousEquiv K σ) (stageIntoSep K E (stageEval K E s).toMul.val) : AlgebraicClosure K)
  rw [h, separableClosureAutContinuousEquiv_apply]
  exact σ.restrictNormal_commutes E _

/-- On each finite Galois stage the geometric-stalk equivalence is the original
affine section evaluation followed by the inclusion into the separable closure. -/
theorem fieldUnitColimitEquiv_ι_val (E : Stage K)
    (s : (etaleMultiplicativeGroupSheaf (Spec (.of K))).obj.obj (op (finiteGaloisEtaleObject K E))) :
    (((fieldUnitColimitEquiv K (finiteGaloisSectionColimitι K (Gm K) E s)).toMul.val :
      SeparableClosure K) : AlgebraicClosure K) =
      ((etaleMultiplicativeGroupSpecSectionsEquiv (Spec (.of K)) (.of E) (ξ K E) s).toMul.val :
        AlgebraicClosure K) :=
  congrArg (fun t : Additive (SeparableClosure K)ˣ => (t.toMul.val : AlgebraicClosure K))
    (eval_stage K E s)

end K124
