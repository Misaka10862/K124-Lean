import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful

open CategoryTheory
noncomputable section
namespace K124.PullbackLift
universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {H : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} H]
  {P : C ⥤ D} {R : D ⥤ C} {Q : E ⥤ H} {S : H ⥤ E}
  (a : P ⊣ R) (b : Q ⊣ S) {U : C ⥤ E} {V : D ⥤ H} (e : R ⋙ U ≅ V ⋙ S)

def comparisonApp (A : C) : Q.obj (U.obj A) ⟶ V.obj (P.obj A) :=
  (b.homEquiv _ _).symm (U.map (a.unit.app A) ≫ e.hom.app (P.obj A))

/-- A commuting direct-image square gives a natural transformation between inverse images. -/
def comparison : U ⋙ Q ⟶ P ⋙ V where
  app := comparisonApp a b e
  naturality A B f := by
    apply (b.homEquiv _ _).injective
    change b.homEquiv _ _ (Q.map (U.map f) ≫ comparisonApp a b e B) =
      b.homEquiv _ _ (comparisonApp a b e A ≫ V.map (P.map f))
    rw [b.homEquiv_naturality_left, b.homEquiv_naturality_right]
    simp only [comparisonApp, Equiv.apply_symm_apply, Category.assoc]
    have hu : f ≫ a.unit.app B = a.unit.app A ≫ R.map (P.map f) := a.unit.naturality f
    rw [← Category.assoc, ← U.map_comp, hu, U.map_comp, Category.assoc]
    exact congrArg (fun t => U.map (a.unit.app A) ≫ t) (e.hom.naturality (P.map f))

def liftedHom (hU : U.FullyFaithful) (A : C) (B : D) :
    (P.obj A ⟶ B) ≃ (Q.obj (U.obj A) ⟶ V.obj B) :=
  (a.homEquiv A B).trans (hU.homEquiv.trans (((e.app B).homToEquiv).trans
    (b.homEquiv _ _).symm))

theorem liftedHom_apply (hU : U.FullyFaithful) (A : C) (B : D) (k : P.obj A ⟶ B) :
    liftedHom a b e hU A B k = (comparison a b e).app A ≫ V.map k := by
  apply (b.homEquiv _ _).injective
  rw [b.homEquiv_naturality_right]
  change b.homEquiv _ _ ((b.homEquiv _ _).symm (U.map (a.homEquiv _ _ k) ≫ e.hom.app B)) =
    b.homEquiv _ _ (comparisonApp a b e A) ≫ S.map (V.map k)
  rw [Equiv.apply_symm_apply, comparisonApp, Equiv.apply_symm_apply, Adjunction.homEquiv_unit,
    U.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun t => U.map (a.unit.app A) ≫ t) (e.hom.naturality k)

/-- It suffices that the large pullback of this particular object belongs to the
essential image of the target lift. This applies to the constant integer sheaf. -/
theorem isIso_comparisonApp_of_iso (hU : U.FullyFaithful) (hV : V.FullyFaithful)
    (A : C) {B : D} (i : Q.obj (U.obj A) ≅ V.obj B) : IsIso ((comparison a b e).app A) := by
  let c := (comparison a b e).app A
  obtain ⟨k,hk⟩ := (liftedHom a b e hU A B).surjective i.hom
  have hck : c ≫ V.map k = i.hom := (liftedHom_apply a b e hU A B k).symm.trans hk
  let s := V.map k ≫ i.inv
  have hcs : c ≫ s = 𝟙 (Q.obj (U.obj A)) := by rw [show s = V.map k ≫ i.inv from rfl, ← Category.assoc, hck, i.hom_inv_id]
  let t := hV.preimage (s ≫ c)
  have ht : V.map t = s ≫ c := hV.map_preimage _
  have ht1 : t = 𝟙 _ := by
    apply (liftedHom a b e hU A _).injective
    rw [liftedHom_apply, liftedHom_apply, V.map_id, ht]
    change c ≫ s ≫ c = c ≫ 𝟙 (V.obj (P.obj A))
    calc
      _ = (c ≫ s) ≫ c := (Category.assoc _ _ _).symm
      _ = c := (congrArg (fun l => l ≫ c) hcs).trans (Category.id_comp c)
      _ = _ := (Category.comp_id c).symm
  exact ⟨⟨s,hcs,ht.symm.trans ((congrArg V.map ht1).trans (V.map_id _))⟩⟩

#print axioms comparison
#print axioms isIso_comparisonApp_of_iso
end K124.PullbackLift
