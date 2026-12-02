import EtaleBrauerEigenInjection

open CategoryTheory AlgebraicGeometry Stacks.Kummer Stacks.EtaleCohomology
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

def etaleBrauerPullback {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (multiplicativeSheaf.{0,0} Y).H 2 →+ (multiplicativeSheaf.{0,0} X).H 2 :=
  (Sheaf.H.map (multiplicativeInverseImageComparison.{0,0} f) 2).comp
    (etaleCohomologyRestrictionMap.{0,0,1} f _ 2)

theorem mapRootsToBrauer_pullback {X Y : Scheme.{0}} (f : X ⟶ Y) (p : ℕ)
    (y : (rootsOfUnitySheaf.{0,0} Y p).H 2) :
    Sheaf.H.map (rootsOfUnityι.{0,0} X p) 2 (rootsOfUnityPullbackMap.{0,0,1} f p 2 y) =
      etaleBrauerPullback f (Sheaf.H.map (rootsOfUnityι.{0,0} Y p) 2 y) := by
  change _ = Sheaf.H.map _ _ (etaleCohomologyRestrictionMap.{0,0,1} f _ 2 _)
  rw [rootsOfUnityPullbackMap_apply, ← Sheaf.H.map_comp_apply,
    rootsOfUnityInverseImageComparison_comp_rootsOfUnityι, Sheaf.H.map_comp_apply,
    etaleCohomologyRestrictionMap_sheafHMap]

theorem etale63ToCoverBrauer_eigen (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ)
    (x : integerEtaleH2Twist63 p) :
    etaleBrauerPullback (primeCyclotomicDeck p u).hom (etale63ToCoverBrauer p x) =
      (((u⁻¹)^62 : (ZMod p)ˣ) : ZMod p).val • etale63ToCoverBrauer p x := by
  let ι := rootsOfUnityι.{0,0} (integralRootCover p) p
  change etaleBrauerPullback _ (Sheaf.H.map ι 2 _) = _ • Sheaf.H.map ι 2 _
  rw [← mapRootsToBrauer_pullback, integerTate63RestrictionToKummer_standardEigen, map_nsmul]

/-- Only the weight -62 part of p-torsion in the cohomological Brauer group of
the actual cover can obstruct vanishing. -/
def coverBrauerWeightVanishes (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ b : (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2, p • b = 0 →
    (∀ u : (ZMod p)ˣ, etaleBrauerPullback (primeCyclotomicDeck p u).hom b =
      (((u⁻¹)^62 : (ZMod p)ˣ) : ZMod p).val • b) → b = 0

theorem etale63_zero_of_coverBrauerWeight (p : ℕ) [Fact p.Prime]
    (hinj : Function.Injective (etale63ToCoverBrauer p)) (hB : coverBrauerWeightVanishes p) :
    Subsingleton (integerEtaleH2Twist63 p) := by
  apply subsingleton_of_forall_eq 0
  intro x
  apply hinj
  rw [map_zero]
  exact hB _ (etale63ToCoverBrauer_p_torsion p x) (fun u => etale63ToCoverBrauer_eigen p u x)

theorem integerK124Subsingleton_of_brauerWeight_and_high_irregular_classes
    (hfg : AddGroup.FG IntegerK124)
    (hTwo : ∀ x : IntegerK124, (2 : ℕ) • x = 0 → x = 0)
    (comp : ∀ p : ℕ, [Fact p.Prime] → 2 < p → NsmulQuotient p IntegerK124 →+ integerEtaleH2Twist63 p)
    (hinj : ∀ (p : ℕ) [Fact p.Prime] (hp : 2 < p), Function.Injective (comp p hp))
    (hB : ∀ (p : ℕ) [Fact p.Prime], 2 < p → coverBrauerWeightVanishes p)
    (hClass : ∀ (p : ℕ) [Fact p.Prime], 100 ≤ p → ¬ IsRegularPrime p → canonicalClassWeight63Vanishes p) :
    Subsingleton IntegerK124 := by
  apply integerK124SubsingletonOfEtaleComparisonsWithoutRationalVanishing hfg hTwo comp hinj
  intro p hp hodd
  apply etale63_zero_of_coverBrauerWeight p _ (hB p hodd)
  by_cases hsmall : p < 100
  · exact etale63ToCoverBrauer_injective_below100 p hodd hsmall
  apply etale63ToCoverBrauer_injective_of_classWeight
  by_cases hr : IsRegularPrime p
  · let K := CyclotomicField p ℚ
    let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
    let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
    have := cyclotomicResidueQuotientSubsingletonOfRegularPrime p K hr
    exact fun z _ => Subsingleton.elim z 0
  · exact hClass p (Nat.le_of_not_gt hsmall) hr

#print axioms etale63ToCoverBrauer_eigen
#print axioms integerK124Subsingleton_of_brauerWeight_and_high_irregular_classes
end K124
