import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.Gabber.Theorem
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.FiniteFieldCohomologicalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionInverseImage
import StacksFrontier.RingTheory.Henselian.Pair.LocalRing
import StacksFrontier.RingTheory.Henselian.Criteria
import IntegerEtaleKummerBrauer
import TateCoefficientTraceDegree

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
noncomputable section
namespace K124
local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

-- The local annihilator argument of Stacks, ReducedExtensionByZeroStatements.
private theorem torsion_of_annihilator {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {F : Sheaf J AddCommGrpCat.{1}} {n : ℕ} (hn : 0 < n)
    (hF : n • 𝟙 F = 0) : Stacks.Torsion.torsionSheafProperty J F := by
  intro U x
  refine ⟨⊤, J.top_mem U, fun V f _ ↦ ⟨n, hn, ?_⟩⟩
  generalize F.obj.map f.op x = y
  have h := congrArg (fun g : F ⟶ F ↦ ((sheafToPresheaf J _).map g).app (Opposite.op V) y) hF
  simp only [Functor.map_nsmul, Functor.map_zero, NatTrans.app_nsmul, NatTrans.app_zero] at h
  simpa using h

/-- Torsion étale cohomology in degree two vanishes on a henselian local
ring with finite residue field, including mixed characteristic. -/
theorem finiteResidue_henselian_H2_zero (A : Type) [CommRing A] [HenselianLocalRing A]
    [Finite (IsLocalRing.ResidueField A)]
    (F : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{1})
    (hF : Stacks.Torsion.torsionSheafProperty _ F) : Subsingleton (Sheaf.H.{1} F 2) := by
  let I := IsLocalRing.maximalIdeal A
  let k := IsLocalRing.ResidueField A
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let P := (etaleAbelianInverseImage.{0,0} i).obj F
  have hP : Stacks.Torsion.torsionSheafProperty (Spec (.of k)).smallEtaleTopology P :=
    torsionSheafProperty_etaleAbelianInverseImage.{0,0} i F hF
  have hz : Subsingleton (Sheaf.H.{1} P 2) :=
    ((Scheme.etaleCohomologicalDimension_le_iff (Spec (.of k)) 1).mp
      (Scheme.etaleCohomologicalDimension_spec_le_one_of_finite k)) P hP 2 (by decide)
  exact (etaleCohomologyRestrictionMap_bijective_of_henselianPair A I
    (henselianPair_maximalIdeal A) F hF 2).injective.subsingleton

/-- Prime-to-residue-characteristic Kummer theory kills the indicated torsion
in the full cohomological Brauer group of the integer ring. -/
theorem finiteResidue_henselian_Brauer_noTorsion (A : Type) [CommRing A] [HenselianLocalRing A]
    [Finite (IsLocalRing.ResidueField A)] (n : ℕ) (hu : IsUnit ((n+1 : ℕ) : A))
    (y : Sheaf.H.{1} (Stacks.Kummer.multiplicativeSheaf.{0,0} (Spec (.of A))) 2)
    (hy : (n+1) • y = 0) : y = 0 := by
  let X := Spec (.of A)
  let S := etaleKummerSheafComplex X n
  let e : (etaleUnitsSheaf X).H 2 ≃+ (Stacks.Kummer.multiplicativeSheaf.{0,0} X).H 2 :=
    AlgebraicGeometry.SmallEtale.extPostcompIsoAddEquiv (etaleUnitsSheafIsoStacksGm X) 2
  have huX : IsUnit (n+1 : Γ(X,⊤)) := by
    simpa only [map_natCast, Nat.cast_add, Nat.cast_one, map_add, map_one] using hu.map (Scheme.ΓSpecIso (.of A)).inv.hom
  have hμ := finiteResidue_henselian_H2_zero A (etaleTateSheaf X (n+1) 1)
    (torsion_of_annihilator (Nat.succ_pos n) (etaleTateSheaf_nsmul_id X (n+1) 1))
  let c := (etaleKummerSheafComplex_rootsIso X n) ≪≫ (etaleFirstTateIsoRoots X n).symm
  have hz : Subsingleton (Sheaf.H.{1} S.X₁ 2) :=
    (AlgebraicGeometry.SmallEtale.extPostcompIsoAddEquiv c 2).injective.subsingleton
  have he : Sheaf.H.map S.g 2 (e.symm y) = 0 := by
    exact (etaleUnitsPower_on_cohomology X n 2 (e.symm y)).trans
      ((map_nsmul e.symm (n+1) y).symm.trans ((congrArg e.symm hy).trans e.symm.map_zero))
  obtain ⟨a, ha⟩ := (etaleKummerCohomology_exact_atUnits X n huX 2 (e.symm y)).mp he
  apply e.symm.injective
  exact (e.symm.map_zero).symm ▸ (ha.symm.trans ((congrArg (Sheaf.H.map S.f 2) (hz.elim a 0)).trans (map_zero _)))

#print axioms finiteResidue_henselian_H2_zero
#print axioms finiteResidue_henselian_Brauer_noTorsion
end K124
end
