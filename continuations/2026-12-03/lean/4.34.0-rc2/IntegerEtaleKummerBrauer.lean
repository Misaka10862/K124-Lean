import IntegerEtaleUnitsPicard
import EtaleKummerPowerAction

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

private theorem isUnit_in_primeInvertedSections (n : ℕ) :
    IsUnit (n + 1 : Γ(integerPrimeInvertedSpec (n + 1), ⊤)) := by
  let R := Localization.Away ((n + 1 : ℕ) : ℤ)
  have h := (isUnit_in_integerPrimeInvertedRing (n + 1)).map (Scheme.ΓSpecIso (.of R)).inv.hom
  simpa only [map_natCast, Nat.cast_add, Nat.cast_one, map_add, map_one] using h

/-- The obstruction in degree two over Z[1/m] for μ_m is exactly the
m-torsion in H²(G_m). The vanishing of Picard on this base has been discharged. -/
def integerEtaleKummerH2EquivUnitsTorsion (n : ℕ) :
    (etaleAbelianRootsSheaf (integerPrimeInvertedSpec (n+1)) n).H 2 ≃+
    ((n+1) • AddMonoidHom.id ((etaleUnitsSheaf (integerPrimeInvertedSpec (n+1))).H 2)).ker := by
  let X := integerPrimeInvertedSpec (n+1)
  let S := etaleKummerSheafComplex X n
  have hu : IsUnit (n+1 : Γ(X, ⊤)) := isUnit_in_primeInvertedSections n
  let f := Sheaf.H.map S.f 2
  have hz : Subsingleton (S.X₃.H 1) := integerEtaleUnitsH1_subsingleton_of_ne_zero _ (Nat.succ_ne_zero n)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨y, hy⟩ := (etaleKummerCohomology_exact_afterBoundary X n hu 1 x).1 hx
    rw [hz.elim y 0, map_zero] at hy
    exact hy.symm
  have hrange : f.range = ((n+1) • AddMonoidHom.id ((etaleUnitsSheaf X).H 2)).ker := by
    ext y
    change y ∈ f.range ↔ (n+1) • y = 0
    have he : Sheaf.H.map S.g 2 y = (n+1) • y := etaleUnitsPower_on_cohomology X n 2 y
    exact (etaleKummerCohomology_exact_atUnits X n hu 2 y).symm.trans
      (iff_of_eq (congrArg (· = 0) he))
  exact (AlgebraicGeometry.SmallEtale.extPostcompIsoAddEquiv (etaleKummerSheafComplex_rootsIso X n).symm 2).trans
    ((AddMonoidHom.ofInjective hi).trans (AddEquiv.addSubgroupCongr hrange))

#print axioms integerEtaleKummerH2EquivUnitsTorsion
end K124
