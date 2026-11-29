import EtaleKummerExact
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The part of the étale Kummer long exact sequence used in degree two. -/

namespace K124

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local instance (X : Scheme.{0}) :
    HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) := by
  have : EssentiallySmall.{1} X.Etale := inferInstance
  letI : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}
  exact IsGrothendieckAbelian.hasExt _

variable (X : Scheme.{0}) (n : ℕ) (h : IsUnit (n + 1 : Γ(X, ⊤)))

private def constantIntegers :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj (AddCommGrpCat.of (ULift.{1} ℤ))

include h in
/-- The connecting map from units to roots of unity in actual étale cohomology. -/
def etaleKummerCohomologyBoundary (i : ℕ) :
    (etaleKummerSheafComplex X n).X₃.H i →+ (etaleKummerSheafComplex X n).X₁.H (i + 1) :=
  (etaleKummerSheafComplex_shortExact X n h).extClass.postcomp (constantIntegers X) rfl

theorem etaleKummerCohomology_exact_beforeBoundary (i : ℕ) :
    Function.Exact (Sheaf.H.map (etaleKummerSheafComplex X n).g i)
      (etaleKummerCohomologyBoundary X n h i) := by
  let hS := etaleKummerSheafComplex_shortExact X n h
  exact (ShortComplex.ab_exact_iff_function_exact _).1
    (Ext.covariant_sequence_exact₃' (constantIntegers X) hS i (i + 1) rfl)

theorem etaleKummerCohomology_exact_afterBoundary (i : ℕ) :
    Function.Exact (etaleKummerCohomologyBoundary X n h i)
      (Sheaf.H.map (etaleKummerSheafComplex X n).f (i + 1)) := by
  let hS := etaleKummerSheafComplex_shortExact X n h
  exact (ShortComplex.ab_exact_iff_function_exact _).1
    (Ext.covariant_sequence_exact₁' (constantIntegers X) hS i (i + 1) rfl)

include h in
theorem etaleKummerCohomology_exact_atUnits (i : ℕ) :
    Function.Exact (Sheaf.H.map (etaleKummerSheafComplex X n).f i)
      (Sheaf.H.map (etaleKummerSheafComplex X n).g i) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (Ext.covariant_sequence_exact₂' (constantIntegers X) (etaleKummerSheafComplex_shortExact X n h) i)

include h in
/-- If the power map has trivial kernel in degree two on unit cohomology,
the boundary identifies the degree-one quotient with degree two for the roots. -/
def etaleKummerH2OfUnitsPowerInjective
    (hi : Function.Injective (Sheaf.H.map (etaleKummerSheafComplex X n).g 2)) :
    (((etaleKummerSheafComplex X n).X₃.H 1) ⧸
      (Sheaf.H.map (etaleKummerSheafComplex X n).g 1).range) ≃+
      (etaleKummerSheafComplex X n).X₁.H 2 := by
  let δ := etaleKummerCohomologyBoundary X n h 1
  let S := etaleKummerSheafComplex X n
  have hKer : δ.ker = (Sheaf.H.map S.g 1).range := by
    ext x
    exact etaleKummerCohomology_exact_beforeBoundary X n h 1 x
  have hSurj : Function.Surjective δ := by
    intro x
    apply (etaleKummerCohomology_exact_afterBoundary X n h 1 x).1
    apply hi
    rw [map_zero]
    exact (etaleKummerCohomology_exact_atUnits X n h 2 (Sheaf.H.map S.f 2 x)).2 ⟨x, rfl⟩
  rw [← hKer]
  exact QuotientAddGroup.quotientKerEquivOfSurjective δ hSurj

#print axioms etaleKummerCohomology_exact_beforeBoundary
#print axioms etaleKummerCohomology_exact_afterBoundary
#print axioms etaleKummerCohomology_exact_atUnits
#print axioms etaleKummerH2OfUnitsPowerInjective

end

end K124
