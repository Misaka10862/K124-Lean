import ExactFunctorKernel
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
noncomputable section
namespace K124.PullbackLift
universe w₀ w₁ w₂
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [HasExt.{w₀} C] [HasExt.{w₁} D] [HasExt.{w₂} E]
set_option backward.isDefEq.respectTransparency false

theorem precomp_iso_zero_iff {A B Z : E} (i : A ≅ B) {n : ℕ} (x : Ext B Z n) :
    (Ext.mk₀ i.hom).comp x (zero_add n) = 0 ↔ x = 0 := by
  constructor
  · intro h
    have t := congrArg (fun y => (Ext.mk₀ i.inv).comp y (zero_add n)) h
    simpa only [Ext.mk₀_comp_mk₀_assoc, i.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using t
  · rintro rfl
    simp

theorem normalized_zero_iff {A B Z T : E} (i : A ≅ B) {n : ℕ} (x : Ext B Z n) (f : Z ⟶ T) :
    ((Ext.mk₀ i.hom).comp x (zero_add n)).comp (Ext.mk₀ f) (add_zero n) = 0 ↔
      x.comp (Ext.mk₀ f) (add_zero n) = 0 := by
  rw [Ext.comp_assoc_of_third_deg_zero]
  exact precomp_iso_zero_iff i _

/-- Strip the identifications of the constant sheaf at both changes of site or universe. -/
theorem raw_zero_of_twice_normalized (U : C ⥤ D) (Q : D ⥤ E)
    [U.Additive] [Q.Additive] [PreservesFiniteLimits U] [PreservesFiniteLimits Q]
    [PreservesFiniteColimits U] [PreservesFiniteColimits Q]
    {A B : C} {A' : D} {A'' Z : E} (i : A' ≅ U.obj A) (j : A'' ≅ Q.obj A')
    (f : Q.obj (U.obj B) ⟶ Z) {n : ℕ} (x : Ext A B n)
    (h : ((Ext.mk₀ j.hom).comp (((Ext.mk₀ i.hom).comp (x.mapExactFunctor U)
      (zero_add n)).mapExactFunctor Q) (zero_add n)).comp (Ext.mk₀ f) (add_zero n) = 0) :
    (x.mapExactFunctor (U ⋙ Q)).comp (Ext.mk₀ f) (add_zero n) = 0 := by
  have h₁ := (normalized_zero_iff j _ f).mp h
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at h₁
  have h₂ := (normalized_zero_iff (Q.mapIso i) _ f).mp h₁
  simpa only [Ext.comp_mapExactFunctor (F := U) (G := Q)] using h₂

#print axioms raw_zero_of_twice_normalized
end K124.PullbackLift
