import EtaleKummerCohomology

/-! Identify the Kummer power endomorphism with integer multiplication on cohomology. -/

namespace K124

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

universe u v w t

private theorem cohomologyMap_nsmul_id {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{w}]
    [HasExt.{t} (Sheaf J AddCommGrpCat.{w})]
    (F : Sheaf J AddCommGrpCat.{w}) (k i : ℕ) (x : F.H i) :
    Sheaf.H.map (k • 𝟙 F) i x = k • x := by
  induction k with
  | zero => simp [Sheaf.H.map_apply]
  | succ k ih =>
    rw [succ_nsmul, Sheaf.H.map_add_apply, Sheaf.H.map_id_apply, ih, succ_nsmul]

local instance (X : Scheme.{0}) :
    HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) := by
  have : EssentiallySmall.{1} X.Etale := inferInstance
  letI : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}
  exact IsGrothendieckAbelian.hasExt _

variable (X : Scheme.{0}) (n : ℕ)

/-- The additive notation for section rings' unit groups converts powers
to the indicated natural multiple. -/
theorem etaleUnitsPower_eq_nsmul : etaleUnitsPower X n = (n + 1) • 𝟙 (etaleUnitsPresheaf X) := by
  ext : 1
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem etaleUnitsSheafPower_eq_nsmul :
    (etaleKummerSheafComplex X n).g = (n + 1) • 𝟙 (etaleUnitsSheaf X) := by
  let F := presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}
  change F.map (etaleUnitsPower X n) = _
  rw [etaleUnitsPower_eq_nsmul, Functor.map_nsmul, F.map_id]

/-- On cohomology the Kummer map is multiplication by the exponent. -/
theorem etaleUnitsPower_on_cohomology (i : ℕ)
    (x : (etaleKummerSheafComplex X n).X₃.H i) :
    (Sheaf.H.map (etaleKummerSheafComplex X n).g i :
      (etaleKummerSheafComplex X n).X₃.H i →+ (etaleKummerSheafComplex X n).X₃.H i) x =
      (n + 1) • x := by
  rw [etaleUnitsSheafPower_eq_nsmul X n]
  exact cohomologyMap_nsmul_id (etaleUnitsSheaf X) (n + 1) i x

#print axioms etaleUnitsPower_eq_nsmul
#print axioms etaleUnitsSheafPower_eq_nsmul
#print axioms etaleUnitsPower_on_cohomology

end

end K124
