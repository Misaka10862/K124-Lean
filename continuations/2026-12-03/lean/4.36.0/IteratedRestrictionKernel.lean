import ExtRestrictionNormalization
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
noncomputable section
namespace K124.PullbackLift
universe w
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [HasExt.{w} C] [HasExt.{w} D] [HasExt.{w} E]
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- Pullback in Ext, including both the constant-object isomorphism and
the morphism on the second coefficient. -/
def normalized (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {A B : C} {A' B' : D} (i : A' ≅ P.obj A) (f : P.obj B ⟶ B') {n : ℕ} (x : Ext A B n) :
    Ext A' B' n := ((Ext.mk₀ i.hom).comp (x.mapExactFunctor P) (zero_add n)).comp (Ext.mk₀ f) (add_zero n)

theorem iterated_normalized_zero_iff (P : C ⥤ D) (Q : D ⥤ E)
    [P.Additive] [Q.Additive] [PreservesFiniteLimits P] [PreservesFiniteLimits Q]
    [PreservesFiniteColimits P] [PreservesFiniteColimits Q]
    {A B : C} {A' B' : D} {A'' B'' : E} (i : A' ≅ P.obj A) (j : A'' ≅ Q.obj A')
    (f : P.obj B ⟶ B') (g : Q.obj B' ⟶ B'') {n : ℕ} (x : Ext A B n) :
    normalized Q j g (normalized P i f x) = 0 ↔
      (x.mapExactFunctor (P ⋙ Q)).comp (Ext.mk₀ (Q.map f ≫ g)) (add_zero n) = 0 := by
  unfold normalized
  rw [normalized_zero_iff j, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, ← Ext.comp_mapExactFunctor x P Q]
  exact normalized_zero_iff (Q.mapIso i) _ _

theorem zero_iff_of_functor_iso {F G : C ⥤ E} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (e : F ≅ G) {A B : C} {T : E}
    (f : F.obj B ⟶ T) (g : G.obj B ⟶ T) (hfg : f = e.hom.app B ≫ g)
    {n : ℕ} (x : Ext A B n) :
    (x.mapExactFunctor F).comp (Ext.mk₀ f) (add_zero n) = 0 ↔
      (x.mapExactFunctor G).comp (Ext.mk₀ g) (add_zero n) = 0 := by
  constructor
  · intro h
    exact restrict_eq_zero_of_mate e.hom g x (hfg ▸ h)
  · intro h
    have hgf : g = e.inv.app B ≫ f := by rw [hfg, e.inv_hom_id_app_assoc]
    exact restrict_eq_zero_of_mate e.inv f x (hgf ▸ h)

#print axioms iterated_normalized_zero_iff
#print axioms zero_iff_of_functor_iso
end K124.PullbackLift
