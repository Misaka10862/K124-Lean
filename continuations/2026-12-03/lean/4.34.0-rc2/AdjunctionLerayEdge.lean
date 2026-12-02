import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.Basic.ExtOneAndVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.CohomologyPullbackMap
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.LerayEdgeInjective
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointDirectSumCohomology

noncomputable section
universe u
namespace K124.Purity
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{u} C] [HasExt.{u} D]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] (a : L ⊣ R)

theorem degreeOneEdge_zero {T : C} {M : D} (x : Ext.{u} T (R.obj M) 1)
    (hx : (x.mapExactFunctor L).comp (Ext.mk₀ (a.counit.app M)) (add_zero 1) = 0) :
    x = 0 := by
  obtain ⟨E,i,p,w,hS,rfl⟩ := (Ext.extClass_surjective_and_eq_iff_iso_and_baerSum C T _).1 x
  rw [Ext.mapExactFunctor_extClass] at hx
  obtain ⟨ξ, hξ⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact L) M
    (Ext.mk₀ (a.counit.app M)) (add_zero 1) hx
  obtain ⟨r, rfl⟩ := (Ext.mk₀_bijective _ _).2 ξ
  change (Ext.mk₀ (L.map i)).comp (Ext.mk₀ r) _ = Ext.mk₀ (a.counit.app M) at hξ
  have hr : L.map i ≫ r = a.counit.app M :=
    (Ext.mk₀_bijective _ _).1 (by simpa only [Ext.mk₀_comp_mk₀] using hξ)
  have hs : i ≫ a.homEquiv E M r = 𝟙 _ := by
    rw [← a.homEquiv_naturality_left, hr]
    rw [← a.homEquiv_symm_id M, Equiv.apply_symm_apply]
  calc
    hS.extClass = hS.extClass.comp (Ext.mk₀ (i ≫ a.homEquiv E M r)) (add_zero 1) := by rw [hs]; simp
    _ = 0 := by
      rw [← Ext.mk₀_comp_mk₀]
      exact hS.extClass_comp_assoc _

/-- Dimension shifting for the absolute degree-two edge, written in the same Ext model as pullback. -/
theorem degreeTwoEdge_zero_of_shortExact [R.Additive] {T : C} {S : ShortComplex D}
    (hS : S.ShortExact) (hR : (S.map R).ShortExact)
    [Injective S.X₂] [Injective (R.obj S.X₂)]
    (x : Ext.{u} T (R.obj S.X₁) 2)
    (hx : (x.mapExactFunctor L).comp (Ext.mk₀ (a.counit.app S.X₁)) (add_zero 2) = 0) :
    x = 0 := by
  have hI : Injective (S.map R).X₂ := inferInstanceAs (Injective (R.obj S.X₂))
  obtain ⟨z, hzx⟩ := Ext.covariant_sequence_exact₁ T hR x (Ext.eq_zero_of_injective _) (by decide : 1+1 = 2)
  let σ : (S.map R).map L ⟶ S :=
    { τ₁ := a.counit.app _
      τ₂ := a.counit.app _
      τ₃ := a.counit.app _
      comm₁₂ := (a.counit.naturality _).symm
      comm₂₃ := (a.counit.naturality _).symm }
  have hnat := ShortComplex.ShortExact.extClass_naturality (hR.map_of_exact L) hS σ
  let e := (z.mapExactFunctor L).comp (Ext.mk₀ (a.counit.app S.X₃)) (add_zero 1)
  have hδ : e.comp hS.extClass (by decide : 1+1=2) = 0 := by
    rw [← hzx, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.comp_assoc_of_third_deg_zero] at hx
    change (z.mapExactFunctor L).comp ((hR.map_of_exact L).extClass.comp (Ext.mk₀ σ.τ₁) _) _ = 0 at hx
    rw [hnat] at hx
    simpa only [e, Ext.comp_assoc_of_second_deg_zero] using hx
  obtain ⟨v,hv⟩ := Ext.covariant_sequence_exact₃ (L.obj T) hS e (by decide : 1+1=2) hδ
  have he : e = 0 := hv.symm.trans (by rw [Ext.eq_zero_of_injective v, Ext.zero_comp])
  have hz : z = 0 := degreeOneEdge_zero a z he
  rw [← hzx, hz, Ext.zero_comp]

#print axioms degreeTwoEdge_zero_of_shortExact
#print axioms degreeOneEdge_zero
end K124.Purity
end
