import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.RootsOfUnitySecondCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.MultiplicativeFirstCohomologyNaturality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.PullbackComposition
import IntegerEtaleUnitsPicard
import NsmulQuotientInjection

open CategoryTheory AlgebraicGeometry Stacks.Kummer Stacks.EtaleCohomology
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

def picardKummerMap (X : Scheme.{0}) {n : ℕ} (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤))) :
    Stacks.Picard.ofScheme X →+ (rootsOfUnitySheaf.{0,0} X n).H 2 :=
  (kummerδ.{1,0,0} X hn hu 1).comp (etaleH1MultiplicativeAddEquivPicard.{1,0,0} X).symm.toAddMonoidHom

theorem picardKummerMap_kernel (X : Scheme.{0}) {n : ℕ} (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤))) :
    (picardKummerMap X hn hu).ker = (nsmulAddMonoidHom (α := Stacks.Picard.ofScheme X) n).range := by
  let e := etaleH1MultiplicativeAddEquivPicard.{1,0,0} X
  have h : (picardKummerMap X hn hu).ker = (kummerδ.{1,0,0} X hn hu 1).ker.map e.toAddMonoidHom := by
    exact AddMonoidHom.ker_comp_addEquiv _ e.symm
  rw [h, ker_kummerδ_one]
  exact e.map_range_nsmulAddMonoidHom n

def picardModKummerMap (X : Scheme.{0}) {n : ℕ} (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤))) :
    NsmulQuotient n (Stacks.Picard.ofScheme X) →+ (rootsOfUnitySheaf.{0,0} X n).H 2 :=
  QuotientAddGroup.lift _ (picardKummerMap X hn hu) (le_of_eq (picardKummerMap_kernel X hn hu).symm)

theorem picardModKummerMap_injective (X : Scheme.{0}) {n : ℕ} (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤))) :
    Function.Injective (picardModKummerMap X hn hu) := by
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  apply (QuotientAddGroup.eq_zero_iff x).2
  change x ∈ (nsmulAddMonoidHom (α := Stacks.Picard.ofScheme X) n).range
  rw [← picardKummerMap_kernel X hn hu]
  exact ha

theorem picardKummerMap_naturality {X Y : Scheme.{0}} (f : X ⟶ Y) {n : ℕ}
    (hn : n ≠ 0) (hu : IsUnit (n : Γ(Y, ⊤))) (x : Stacks.Picard.ofScheme Y) :
    rootsOfUnityPullbackMap.{0,0,1} f n 2 (picardKummerMap Y hn hu x) =
      picardKummerMap X hn (isUnit_natCast_of_hom f hu) (Stacks.Picard.schemePullbackClassHom f x) := by
  let eX := etaleH1MultiplicativeAddEquivPicard.{1,0,0} X
  let eY := etaleH1MultiplicativeAddEquivPicard.{1,0,0} Y
  let b := eY.symm x
  have hh := etaleH1MultiplicativeAddEquivPicard_naturality.{1,0,0} f b
  have he : eX (Sheaf.H.map (multiplicativeInverseImageComparison.{0,0} f) 1
      (etaleCohomologyRestrictionMap.{0,0,1} f _ 1 b)) = Stacks.Picard.schemePullbackClassHom f x :=
    hh.trans (congrArg (Stacks.Picard.schemePullbackClassHom f) (eY.apply_symm_apply x))
  have hδ := etaleCohomologyRestrictionMap_kummerExtClass.{0,0,1} f hn hu 1 2 rfl b
  exact hδ.trans (congrArg (kummerδ.{1,0,0} X hn (isUnit_natCast_of_hom f hu) 1)
    (eX.eq_symm_apply.mpr he))

/-- Naturality after passing to the actual Picard quotient. -/
theorem picardModKummerMap_naturality {X Y : Scheme.{0}} (f : X ⟶ Y) {n : ℕ}
    (hn : n ≠ 0) (hu : IsUnit (n : Γ(Y, ⊤))) (x : NsmulQuotient n (Stacks.Picard.ofScheme Y)) :
    rootsOfUnityPullbackMap.{0,0,1} f n 2 (picardModKummerMap Y hn hu x) =
      picardModKummerMap X hn (isUnit_natCast_of_hom f hu)
        (nsmulQuotientMap n (Stacks.Picard.schemePullbackClassHom f) x) := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  exact picardKummerMap_naturality f hn hu p

theorem picardModKummerMap_surjective_of_noBrauerTorsion (X : Scheme.{0}) {n : ℕ}
    (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤)))
    (hBr : ∀ z : (multiplicativeSheaf.{0,0} X).H 2, n • z = 0 → z = 0) :
    Function.Surjective (picardModKummerMap X hn hu) := by
  intro y
  let ι := rootsOfUnityι.{0,0} X n
  have hy : Sheaf.H.map ι 2 y = 0 := by
    apply hBr
    have hzero := (mem_range_sheafH_map_rootsOfUnityι_iff X hn hu 2 (Sheaf.H.map ι 2 y)).1 ⟨y, rfl⟩
    exact (sheafH_map_powMap X n 2 _).symm.trans hzero
  obtain ⟨z, hz⟩ := (mem_range_kummerδ_iff X hn hu 1 y).2 hy
  let e := etaleH1MultiplicativeAddEquivPicard.{1,0,0} X
  refine ⟨QuotientAddGroup.mk (e z), ?_⟩
  change kummerδ.{1,0,0} X hn hu 1 (e.symm (e z)) = y
  simpa only [e.symm_apply_apply] using hz

#print axioms picardModKummerMap_injective
#print axioms picardModKummerMap_naturality
#print axioms picardModKummerMap_surjective_of_noBrauerTorsion
end K124
