import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
noncomputable section
namespace K124.PullbackLift
universe u v u' v' w w'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- To reflect zero on restriction it suffices to compare exact functors on the
source of Ext by an isomorphism. No normalization choice for that isomorphism is needed. -/
theorem restrict_eq_zero_of_mate (τ : F ⟶ G) {A B : C} [IsIso (τ.app A)]
    {Z : D} (ψ : G.obj B ⟶ Z) {n : ℕ} (x : Ext A B n)
    (hx : (x.mapExactFunctor F).comp (Ext.mk₀ (τ.app B ≫ ψ)) (add_zero n) = 0) :
    (x.mapExactFunctor G).comp (Ext.mk₀ ψ) (add_zero n) = 0 := by
  let y := (x.mapExactFunctor G).comp (Ext.mk₀ ψ) (add_zero n)
  have h : (Ext.mk₀ (τ.app A)).comp y (zero_add n) = 0 := by
    dsimp only [y]
    rw [← Ext.comp_assoc_of_third_deg_zero, ← Ext.mapExactFunctor_comp_mk₀_natTransApp,
      Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    exact hx
  have hi := congrArg (fun z => (Ext.mk₀ (inv (τ.app A))).comp z (zero_add n)) h
  simpa only [Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using hi

#print axioms restrict_eq_zero_of_mate
end K124.PullbackLift
